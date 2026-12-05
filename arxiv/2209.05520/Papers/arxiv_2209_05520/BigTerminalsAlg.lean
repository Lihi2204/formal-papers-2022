module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Grandoni, Claire Mathieu, Hang
   Zhou, "Unsplittable Euclidean Capacitated Vehicle Routing: A $(2+\epsilon)$-Approximation
   Algorithm", arXiv:2209.05520, https://arxiv.org/abs/2209.05520. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05520.PolyListUtils
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives

/-!
# Algorithm 1 (`alg:big-terminals`, Section 4) and Polynomial-Time Certificate

Defines the fixed-parameter configuration `BigParams`, the adaptive-rounding bucket/demand/cost
tables, Algorithm 1 (`BigParams.algBigTerminals`, `main.tex:330-352`), and its multi-tape
polynomial-time computability certificate `BigParams.computableInPolyTime_algBigTerminals`.
-/

public section

namespace Papers.arxiv_2209_05520

open Turing.MultiTapeTM

/-- Fixed-parameter configuration for `alg:big-terminals` (dependent only on `ε` and `C`,
independent of the input `x`). -/
@[ext] structure BigParams where
  /-- Rational polar grid parameters (`RatPolarParams.ofEpsC`). -/
  rp : RatPolarParams
  /-- Number of adaptive-rounding groups per center (`G ≥ 1`). -/
  G : ℕ
  /-- Positivity of `G`. -/
  hG : 1 ≤ G
  /-- Maximum number of big terminals per tour (`L ≥ 1`). -/
  L : ℕ
  /-- Positivity of `L`. -/
  hL : 1 ≤ L
  /-- Integer-scaled distance precision (`prec ≥ 2`). -/
  prec : ℕ
  /-- `prec ≥ 2` for `(1 - 1 / prec)` relative accuracy. -/
  hprec : 2 ≤ prec

namespace BigParams

/-- Total number of polar grid centers `K = N1 * N2`. -/
@[expose] def numCenters (bp : BigParams) : ℕ :=
  bp.rp.allIdxs.length

/-- Total number of `(center, group)` terminal types `T = K * G`. -/
@[expose] def numTypes (bp : BigParams) : ℕ :=
  bp.numCenters * bp.G

theorem numTypes_eq (bp : BigParams) : bp.numTypes = bp.numCenters * bp.G := rfl

/-- Fixed list of all nonempty tour types of length `1 ≤ len ≤ L` over `numTypes` types. -/
@[expose] def tourTypes (bp : BigParams) : List (List ℕ) :=
  allTourTypes bp.numTypes bp.L

/-- Number of distinct tour types `M_tour` (a constant depending only on `bp`). -/
@[expose] def numTourTypes (bp : BigParams) : ℕ :=
  bp.tourTypes.length

theorem numTourTypes_eq (bp : BigParams) : bp.numTourTypes = bp.tourTypes.length := rfl

/-- Closest center index in `{0, ..., numCenters - 1}` for rational point `p`. -/
@[expose] def closestCenterIdx (bp : BigParams) (depot : RatPoint) (dminHat : ℚ)
    (p : RatPoint) : ℕ :=
  bp.rp.allIdxs.idxOf (bp.rp.closestRatCenter depot dminHat p)

theorem closestCenterIdx_lt (bp : BigParams) (depot : RatPoint) (dminHat : ℚ) (p : RatPoint) :
    bp.closestCenterIdx depot dminHat p < bp.numCenters := by
  unfold closestCenterIdx numCenters
  refine List.idxOf_lt_length_iff.mpr ?_
  exact (bp.rp.mem_allIdxs_iff _).mpr (bp.rp.closestRatCenter_lt depot dminHat p)

/-- List of rational center coordinates indexed by `c ∈ {0, ..., numCenters - 1}`. -/
@[expose] def centerPoints (bp : BigParams) (depot : RatPoint) (dminHat : ℚ) : List RatPoint :=
  bp.rp.allIdxs.map fun ij => bp.rp.ratCenter depot dminHat ij.1 ij.2

theorem centerPoints_eq (bp : BigParams) (depot : RatPoint) (dminHat : ℚ) :
    bp.centerPoints depot dminHat =
      bp.rp.allIdxs.map fun ij => bp.rp.ratCenter depot dminHat ij.1 ij.2 := rfl

/-- Groups `(origIdx, demand)` partitioned across all `numCenters * G` types `τ = c * G + g`. -/
@[expose] def typedGroups (bp : BigParams) (x : RatCVRPInput) (dminHat : ℚ) :
    List (List (ℕ × ℚ)) :=
  let entries := x.2.zipIdx.map fun p =>
    (bp.closestCenterIdx x.1 dminHat p.1.1, (p.2, p.1.2))
  (List.range bp.numCenters).flatMap fun c =>
    let qc := sortByKey Prod.snd ((entries.filter fun e => decide (e.1 = c)).map Prod.snd)
    (List.range bp.G).map fun g => takeGroup bp.G qc g

theorem typedGroups_eq (bp : BigParams) (x : RatCVRPInput) (dminHat : ℚ) :
    bp.typedGroups x dminHat =
      let entries := x.2.zipIdx.map fun p =>
        (bp.closestCenterIdx x.1 dminHat p.1.1, (p.2, p.1.2))
      (List.range bp.numCenters).flatMap fun c =>
        let qc := sortByKey Prod.snd ((entries.filter fun e => decide (e.1 = c)).map Prod.snd)
        (List.range bp.G).map fun g => takeGroup bp.G qc g := rfl

/-- Buckets of original terminal indices for each type `τ < numTypes`. -/
@[expose] def typedBuckets (bp : BigParams) (x : RatCVRPInput) (dminHat : ℚ) :
    List (List ℕ) :=
  (bp.typedGroups x dminHat).map fun grp => grp.map Prod.fst

theorem typedBuckets_eq (bp : BigParams) (x : RatCVRPInput) (dminHat : ℚ) :
    bp.typedBuckets x dminHat =
      (bp.typedGroups x dminHat).map fun grp => grp.map Prod.fst := rfl

/-- Terminal count per type `τ < numTypes`. -/
@[expose] def typedCounts (bp : BigParams) (x : RatCVRPInput) (dminHat : ℚ) : List ℕ :=
  (bp.typedBuckets x dminHat).map List.length

/-- Rounded demand for each type `τ < numTypes` (max demand in its sorted group, `0` if empty). -/
@[expose] def typedDemands (bp : BigParams) (x : RatCVRPInput) (dminHat : ℚ) : List ℚ :=
  (bp.typedGroups x dminHat).map fun grp => (grp.getLastD (0, 0)).2

theorem typedDemands_eq (bp : BigParams) (x : RatCVRPInput) (dminHat : ℚ) :
    bp.typedDemands x dminHat =
      (bp.typedGroups x dminHat).map fun grp => (grp.getLastD (0, 0)).2 := rfl

/-- Rational center position for each type `τ < numTypes`. -/
@[expose] def typedPositions (bp : BigParams) (depot : RatPoint) (dminHat : ℚ) :
    List RatPoint :=
  let cpts := bp.centerPoints depot dminHat
  (List.range bp.numTypes).map fun τ => cpts.getD (τ / bp.G) depot

theorem typedPositions_eq (bp : BigParams) (depot : RatPoint) (dminHat : ℚ) :
    bp.typedPositions depot dminHat =
      let cpts := bp.centerPoints depot dminHat
      (List.range bp.numTypes).map fun τ => cpts.getD (τ / bp.G) depot := rfl

/-- Integer-scaled Euclidean cost of every tour type `w ∈ bp.tourTypes`. -/
@[expose] def tourTypeCosts (bp : BigParams) (depot : RatPoint) (dminHat : ℚ) : List ℕ :=
  let cpts := bp.centerPoints depot dminHat
  let D := commonDen (depot, cpts.map fun p => (p, 0))
  let tpos := bp.typedPositions depot dminHat
  bp.tourTypes.map fun w => intTourPointsCost bp.prec D depot (w.map fun τ => tpos.getD τ depot)

theorem tourTypeCosts_eq (bp : BigParams) (depot : RatPoint) (dminHat : ℚ) :
    bp.tourTypeCosts depot dminHat =
      let cpts := bp.centerPoints depot dminHat
      let D := commonDen (depot, cpts.map fun p => (p, 0))
      let tpos := bp.typedPositions depot dminHat
      bp.tourTypes.map fun w =>
        intTourPointsCost bp.prec D depot (w.map fun τ => tpos.getD τ depot) := rfl

/-- Capacity-feasibility flags (`sum of rounded demands ≤ 1`) for every tour type `w`. -/
@[expose] def tourTypeValids (bp : BigParams) (x : RatCVRPInput) (dminHat : ℚ) : List Bool :=
  let tdems := bp.typedDemands x dminHat
  bp.tourTypes.map fun w => decide ((w.map fun τ => tdems.getD τ 0).sum ≤ 1)

theorem tourTypeValids_eq (bp : BigParams) (x : RatCVRPInput) (dminHat : ℚ) :
    bp.tourTypeValids x dminHat =
      let tdems := bp.typedDemands x dminHat
      bp.tourTypes.map fun w => decide ((w.map fun τ => tdems.getD τ 0).sum ≤ 1) := rfl

/-- Fallback all-singleton tour-type frequency vector matching `counts`. -/
@[expose] def singletonVec (bp : BigParams) (counts : List ℕ) : List ℕ :=
  bp.tourTypes.map fun w => if w.length = 1 then counts.getD (w.headD 0) 0 else 0

theorem singletonVec_eq (bp : BigParams) (counts : List ℕ) :
    bp.singletonVec counts =
      bp.tourTypes.map fun w => if w.length = 1 then counts.getD (w.headD 0) 0 else 0 := rfl

/-- Check whether count vector `v` uses only capacity-feasible tour types and covers every
terminal type `τ < numTypes` with exact multiplicity `counts[τ]`. -/
@[expose] def vecFeasible (bp : BigParams) (counts : List ℕ) (valids : List Bool)
    (v : List ℕ) : Bool :=
  ((valids.zip v).all fun p => decide (p.2 = 0) || p.1) &&
    (List.range bp.numTypes).all fun τ =>
      decide (((bp.tourTypes.zip v).map fun p => p.2 * p.1.count τ).sum = counts.getD τ 0)

theorem vecFeasible_eq (bp : BigParams) (counts : List ℕ) (valids : List Bool) (v : List ℕ) :
    bp.vecFeasible counts valids v =
      (((valids.zip v).all fun p => decide (p.2 = 0) || p.1) &&
        (List.range bp.numTypes).all fun τ =>
          decide (((bp.tourTypes.zip v).map fun p => p.2 * p.1.count τ).sum =
            counts.getD τ 0)) := rfl

/-- Integer-scaled total cost of a tour-type frequency vector `v`. -/
@[expose] def vecCost (costs v : List ℕ) : ℕ :=
  ((costs.zip v).map fun p => p.1 * p.2).sum

theorem vecCost_eq (costs v : List ℕ) :
    vecCost costs v = ((costs.zip v).map fun p => p.1 * p.2).sum := rfl

/-- **Algorithm 1 (`alg:big-terminals`, `main.tex:330-352`)**:
Move big terminals to closest polar grid centers, sort and adaptively round demands in `G` groups
per center, solve the concise rounded instance `I'` via polynomial-time enumeration over
tour-type count vectors minimizing integer-scaled Euclidean cost, and return the realized
original-terminal tours (moving back to original terminal positions). -/
@[expose] def algBigTerminals (bp : BigParams) (x : RatCVRPInput) : CVRPSolution :=
  if x.2.isEmpty then []
  else
    let dminSq := minRatSqDist x
    if decide (dminSq ≤ 0) then (List.range x.2.length).map fun i => [i]
    else
      let dminHat := ratSqrtApprox bp.rp.sqrtPrec dminSq
      let buckets := bp.typedBuckets x dminHat
      let counts := buckets.map List.length
      let valids := bp.tourTypeValids x dminHat
      let costs := bp.tourTypeCosts x.1 dminHat
      let initV := bp.singletonVec counts
      let validVecs := (boundedVecs x.2.length bp.numTourTypes).filter
        (bp.vecFeasible counts valids)
      let vBest := argminBy (vecCost costs) (fun a b => decide (a < b)) initV validVecs
      let chosenTours := (bp.tourTypes.zip vBest).flatMap fun p => List.replicate p.2 p.1
      realizeTours buckets chosenTours

theorem algBigTerminals_eq (bp : BigParams) (x : RatCVRPInput) :
    bp.algBigTerminals x =
      if x.2.isEmpty then []
      else
        let dminSq := minRatSqDist x
        if decide (dminSq ≤ 0) then (List.range x.2.length).map fun i => [i]
        else
          let dminHat := ratSqrtApprox bp.rp.sqrtPrec dminSq
          let buckets := bp.typedBuckets x dminHat
          let counts := buckets.map List.length
          let valids := bp.tourTypeValids x dminHat
          let costs := bp.tourTypeCosts x.1 dminHat
          let initV := bp.singletonVec counts
          let validVecs := (boundedVecs x.2.length bp.numTourTypes).filter
            (bp.vecFeasible counts valids)
          let vBest := argminBy (vecCost costs) (fun a b => decide (a < b)) initV validVecs
          let chosenTours := (bp.tourTypes.zip vBest).flatMap fun p => List.replicate p.2 p.1
          realizeTours buckets chosenTours := rfl

/-! ### Polynomial-Time Helpers and Certificate for `algBigTerminals` -/

private theorem computableInPolyTime_ratSumFixed {γ : Type} {encIn : γ ↪ List Bool}
    (w : List ℕ) (f : γ → ℕ → ℚ)
    (hf : ∀ τ ∈ w, ComputableInPolyTime (fun x => f x τ) encIn encRat) :
    ComputableInPolyTime (fun x => (w.map (f x)).sum) encIn encRat := by
  induction w with
  | nil =>
    exact ComputableInPolyTime.const (encIn := encIn) (encOut := encRat) (0 : ℚ)
  | cons τ ws ih =>
    have hhead := hf τ List.mem_cons_self
    have htail := ih (fun a ha => hf a (List.mem_cons_of_mem _ ha))
    exact computableInPolyTime_congr (ComputableInPolyTime.rat_add' hhead htail) fun _ => rfl

private theorem computableInPolyTime_intTourPointsCostFixed {γ : Type} {encIn : γ ↪ List Bool}
    (M : ℕ) {D : γ → ℕ} {depot : γ → RatPoint}
    (hD : ComputableInPolyTime D encIn encNat)
    (hdep : ComputableInPolyTime depot encIn encRatPoint)
    (w : List ℕ) (pt : γ → ℕ → RatPoint)
    (hpt : ∀ τ ∈ w, ComputableInPolyTime (fun x => pt x τ) encIn encRatPoint) :
    ComputableInPolyTime
      (fun x => intTourPointsCost M (D x) (depot x) (w.map (pt x))) encIn encNat := by
  cases w with
  | nil =>
    exact computableInPolyTime_congr
      (ComputableInPolyTime.const (encIn := encIn) (encOut := encNat) 0)
      fun x => by simp [intTourPointsCost_eq]
  | cons τ0 ws =>
    have h0 := hpt τ0 List.mem_cons_self
    have hfirst := (computableInPolyTime_intScaledDist M).comp ((hD.prod hdep).prod h0)
    have hchain : ∀ (a : γ → RatPoint) (l : List ℕ),
        ComputableInPolyTime a encIn encRatPoint →
        (∀ τ ∈ l, ComputableInPolyTime (fun x => pt x τ) encIn encRatPoint) →
        ComputableInPolyTime
          (fun x => (((a x :: l.map (pt x)).zip (l.map (pt x) ++ [depot x])).map
            fun e => intScaledDist M (D x) e.1 e.2).sum) encIn encNat := by
      intro a l
      induction l generalizing a with
      | nil =>
        intro ha _
        have hedge := (computableInPolyTime_intScaledDist M).comp ((hD.prod ha).prod hdep)
        exact computableInPolyTime_congr hedge fun x => by simp
      | cons τ1 rest ih =>
        intro ha hl
        have h1 := hl τ1 List.mem_cons_self
        have hedge := (computableInPolyTime_intScaledDist M).comp ((hD.prod ha).prod h1)
        have htail := ih (fun x => pt x τ1) h1 (fun b hb => hl b (List.mem_cons_of_mem _ hb))
        exact computableInPolyTime_congr (ComputableInPolyTime.binary_add' hedge htail) fun x => by
          simp
    have hrest := hchain (fun x => pt x τ0) ws h0 (fun b hb => hpt b (List.mem_cons_of_mem _ hb))
    exact computableInPolyTime_congr (ComputableInPolyTime.binary_add' hfirst hrest) fun x => by
      simp [intTourPointsCost_eq]

private theorem computableInPolyTime_ratCenter_const (P : RatPolarParams) (i j : ℕ) :
    ComputableInPolyTime (fun q : RatPoint × ℚ => P.ratCenter q.1 q.2 i j)
      (encPair encRatPoint encRat) encRatPoint := by
  let encQ := encPair encRatPoint encRat
  have hdep := ComputableInPolyTime.fst encRatPoint encRat
  have hdmin := ComputableInPolyTime.snd encRatPoint encRat
  have hfac := ComputableInPolyTime.const (encIn := encQ) (encOut := encRat)
    ((1 : ℚ) + (i : ℚ) * P.qStep)
  have hrad := ComputableInPolyTime.rat_mul' hfac hdmin
  have hux := ComputableInPolyTime.const (encIn := encQ) (encOut := encRat)
    (pythagRay P.m j).1
  have huy := ComputableInPolyTime.const (encIn := encQ) (encOut := encRat)
    (pythagRay P.m j).2
  have hx := ComputableInPolyTime.rat_add'
    ((ComputableInPolyTime.fst encRat encRat).comp hdep)
    (ComputableInPolyTime.rat_mul' hrad hux)
  have hy := ComputableInPolyTime.rat_add'
    ((ComputableInPolyTime.snd encRat encRat).comp hdep)
    (ComputableInPolyTime.rat_mul' hrad huy)
  exact computableInPolyTime_congr (hx.prod hy) fun _ => rfl

private theorem computableInPolyTime_idxOf_const {α : Type} [DecidableEq α]
    {encA : α ↪ List Bool} (heq : ComputableInPolyTime (fun p : α × α => decide (p.1 = p.2))
      (encPair encA encA) encBool) (l : List α) :
    ComputableInPolyTime (fun a : α => l.idxOf a) encA encNat := by
  induction l with
  | nil =>
    exact computableInPolyTime_congr
      (ComputableInPolyTime.const (encIn := encA) (encOut := encNat) 0) fun _ => by simp
  | cons b bs ih =>
    have htest := heq.comp
      ((ComputableInPolyTime.const (encIn := encA) (encOut := encA) b).prod
        (ComputableInPolyTime.id' (encIn := encA)))
    have hsucc := ComputableInPolyTime.binary_add' ih
      (ComputableInPolyTime.const (encIn := encA) (encOut := encNat) 1)
    refine computableInPolyTime_congr
      (ComputableInPolyTime.ite' htest
        (ComputableInPolyTime.const (encIn := encA) (encOut := encNat) 0) hsucc) fun a => ?_
    simp only [List.idxOf_cons, beq_iff_eq]
    by_cases h : b = a <;> simp [h]

private theorem computableInPolyTime_centerPoints (bp : BigParams) :
    ComputableInPolyTime (fun q : RatPoint × ℚ => bp.centerPoints q.1 q.2)
      (encPair encRatPoint encRat) (encList encRatPoint) := by
  have hm := ComputableInPolyTime.mapConst bp.rp.allIdxs
    (f := fun (q : RatPoint × ℚ) (ij : ℕ × ℕ) => bp.rp.ratCenter q.1 q.2 ij.1 ij.2)
    fun ij _ => computableInPolyTime_ratCenter_const bp.rp ij.1 ij.2
  exact computableInPolyTime_congr hm fun _ => rfl

private theorem computableInPolyTime_typedPositions (bp : BigParams) :
    ComputableInPolyTime (fun q : RatPoint × ℚ => bp.typedPositions q.1 q.2)
      (encPair encRatPoint encRat) (encList encRatPoint) := by
  let encQ := encPair encRatPoint encRat
  have hdep := ComputableInPolyTime.fst encRatPoint encRat
  have hcpts := computableInPolyTime_centerPoints bp
  have hm := ComputableInPolyTime.mapConst (List.range bp.numTypes)
    (f := fun (q : RatPoint × ℚ) τ => (bp.centerPoints q.1 q.2).getD (τ / bp.G) q.1)
    fun τ _ => by
      have hin := ComputableInPolyTime.binary_lt'
        (ComputableInPolyTime.const (encIn := encQ) (encOut := encNat) (τ / bp.G))
        (ComputableInPolyTime.unary_to_binary.comp
          ((ComputableInPolyTime.length_list encRatPoint).comp hcpts))
      have hget := ComputableInPolyTime.listGetD_binary (encA := encRatPoint)
        (encL := encList encRatPoint) (0, 0) hcpts
        (ComputableInPolyTime.const (encIn := encQ) (encOut := encNat) (τ / bp.G))
      refine computableInPolyTime_congr (hin.ite hget hdep) fun q => ?_
      simp only [Function.comp_apply]
      by_cases h : τ / bp.G < (bp.centerPoints q.1 q.2).length
      · simp only [h, decide_true, ↓reduceIte, getD_of_lt _ _ h]
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, getD_of_ge _ _ (not_lt.mp h)]
  exact computableInPolyTime_congr hm fun _ => rfl

private theorem computableInPolyTime_tourTypeCosts (bp : BigParams) :
    ComputableInPolyTime (fun q : RatPoint × ℚ => bp.tourTypeCosts q.1 q.2)
      (encPair encRatPoint encRat) (encList encNat) := by
  let encQ := encPair encRatPoint encRat
  have hdep := ComputableInPolyTime.fst encRatPoint encRat
  have hcpts := computableInPolyTime_centerPoints bp
  have htpos := computableInPolyTime_typedPositions bp
  have hD_raw := computableInPolyTime_commonDen.comp
    (hdep.prod ((ComputableInPolyTime.map
      ((ComputableInPolyTime.id' (encIn := encRatPoint)).prod
        (ComputableInPolyTime.const (encIn := encRatPoint) (encOut := encRat) (0 : ℚ)))).comp
      hcpts))
  have hD : ComputableInPolyTime
      (fun q : RatPoint × ℚ => commonDen (q.1, (bp.centerPoints q.1 q.2).map fun p => (p, 0)))
      encQ encNat := computableInPolyTime_congr hD_raw fun _ => rfl
  have hm := ComputableInPolyTime.mapConst bp.tourTypes
    (encIn := encQ) (encB := encNat)
    (f := fun (q : RatPoint × ℚ) w =>
      intTourPointsCost bp.prec
        (commonDen (q.1, (bp.centerPoints q.1 q.2).map fun p => (p, 0)))
        q.1 (w.map fun τ => (bp.typedPositions q.1 q.2).getD τ q.1))
    fun w _ => by
      refine computableInPolyTime_intTourPointsCostFixed bp.prec hD hdep w
        (fun q τ => (bp.typedPositions q.1 q.2).getD τ q.1) fun τ _ => ?_
      have hin := ComputableInPolyTime.binary_lt'
        (ComputableInPolyTime.const (encIn := encQ) (encOut := encNat) τ)
        (ComputableInPolyTime.unary_to_binary.comp
          ((ComputableInPolyTime.length_list encRatPoint).comp htpos))
      have hget := ComputableInPolyTime.listGetD_binary (encA := encRatPoint)
        (encL := encList encRatPoint) (0, 0) htpos
        (ComputableInPolyTime.const (encIn := encQ) (encOut := encNat) τ)
      refine computableInPolyTime_congr (hin.ite hget hdep) fun q => ?_
      simp only [Function.comp_apply]
      by_cases h : τ < (bp.typedPositions q.1 q.2).length
      · simp only [h, decide_true, ↓reduceIte, getD_of_lt _ _ h]
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, getD_of_ge _ _ (not_lt.mp h)]
  exact computableInPolyTime_congr hm fun _ => rfl

private theorem computableInPolyTime_typedGroups (bp : BigParams) :
    ComputableInPolyTime (fun q : RatCVRPInput × ℚ => bp.typedGroups q.1 q.2)
      (encPair encCVRPInput encRat) (encList (encList (encPair encNat encRat))) := by
  let encQ := encPair encCVRPInput encRat
  have hx := ComputableInPolyTime.fst encCVRPInput encRat
  have hdmin := ComputableInPolyTime.snd encCVRPInput encRat
  have hdep := (ComputableInPolyTime.fst encRatPoint (encList encTerminal)).comp hx
  have hterms := (ComputableInPolyTime.snd encRatPoint (encList encTerminal)).comp hx
  have heq_pair : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ℕ × ℕ) => decide (p.1 = p.2))
      (encPair (encPair encNat encNat) (encPair encNat encNat)) encBool := by
    have h1 := ComputableInPolyTime.decide_eq'
      ((ComputableInPolyTime.fst encNat encNat).comp
        (ComputableInPolyTime.fst (encPair encNat encNat) (encPair encNat encNat)))
      ((ComputableInPolyTime.fst encNat encNat).comp
        (ComputableInPolyTime.snd (encPair encNat encNat) (encPair encNat encNat)))
    have h2 := ComputableInPolyTime.decide_eq'
      ((ComputableInPolyTime.snd encNat encNat).comp
        (ComputableInPolyTime.fst (encPair encNat encNat) (encPair encNat encNat)))
      ((ComputableInPolyTime.snd encNat encNat).comp
        (ComputableInPolyTime.snd (encPair encNat encNat) (encPair encNat encNat)))
    refine computableInPolyTime_congr (ComputableInPolyTime.bool_and' h1 h2) fun p => ?_
    rcases p with ⟨⟨a, b⟩, ⟨c, d⟩⟩
    by_cases h1 : a = c <;> by_cases h2 : b = d <;> simp [h1, h2]
  have hidxOf := computableInPolyTime_idxOf_const heq_pair bp.rp.allIdxs
  have hclosest := hidxOf.comp (RatPolarParams.computableInPolyTime_closestRatCenter bp.rp)
  have hzi := (ComputableInPolyTime.zipIdx encTerminal).comp hterms
  have hentry_fn : ComputableInPolyTime
      (fun r : (RatPoint × ℚ) × ((RatPoint × ℚ) × ℕ) =>
        (bp.closestCenterIdx r.1.1 r.1.2 r.2.1.1, (r.2.2, r.2.1.2)))
      (encPair (encPair encRatPoint encRat) (encPair encTerminal encUnary))
      (encPair encNat (encPair encNat encRat)) := by
    have hr1 := ComputableInPolyTime.fst (encPair encRatPoint encRat) (encPair encTerminal encUnary)
    have hr2 := ComputableInPolyTime.snd (encPair encRatPoint encRat) (encPair encTerminal encUnary)
    have hpt := (ComputableInPolyTime.fst encRatPoint encRat).comp
      ((ComputableInPolyTime.fst encTerminal encUnary).comp hr2)
    have hdem := (ComputableInPolyTime.snd encRatPoint encRat).comp
      ((ComputableInPolyTime.fst encTerminal encUnary).comp hr2)
    have hidx := ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.snd encTerminal encUnary).comp hr2)
    have hc := hclosest.comp (hr1.prod hpt)
    exact computableInPolyTime_congr (hc.prod (hidx.prod hdem)) fun _ => rfl
  have hentries := ComputableInPolyTime.mapWith hentry_fn (hdep.prod hdmin) hzi
  have hsort := computableInPolyTime_sortByKey
    (ComputableInPolyTime.snd encNat encRat)
  have hcenter_groups : ∀ c ∈ List.range bp.numCenters,
      ComputableInPolyTime
        (fun q : RatCVRPInput × ℚ =>
          let entries := q.1.2.zipIdx.map fun p =>
            (bp.closestCenterIdx q.1.1 q.2 p.1.1, (p.2, p.1.2))
          let qc := sortByKey Prod.snd ((entries.filter fun e => decide (e.1 = c)).map Prod.snd)
          (List.range bp.G).map fun g => takeGroup bp.G qc g)
        encQ (encList (encList (encPair encNat encRat))) := by
    intro c _
    have hflt_pred := ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.fst encNat (encPair encNat encRat))
      (ComputableInPolyTime.const (encIn := encPair encNat (encPair encNat encRat))
        (encOut := encNat) c)
    have hqc := hsort.comp
      ((ComputableInPolyTime.map (ComputableInPolyTime.snd encNat (encPair encNat encRat))).comp
        ((ComputableInPolyTime.filter hflt_pred).comp hentries))
    have hgrps := ComputableInPolyTime.mapConst (List.range bp.G)
      (f := fun q g => takeGroup bp.G
        (sortByKey Prod.snd
          (((q.1.2.zipIdx.map fun p =>
            (bp.closestCenterIdx q.1.1 q.2 p.1.1, (p.2, p.1.2))).filter
              fun e => decide (e.1 = c)).map Prod.snd)) g)
      fun g _ => computableInPolyTime_congr
        ((computableInPolyTime_takeGroup (encA := encPair encNat encRat) bp.G g).comp hqc)
        fun _ => rfl
    exact computableInPolyTime_congr hgrps fun _ => rfl
  have hnested := ComputableInPolyTime.mapConst (List.range bp.numCenters) hcenter_groups
  have hflat := (ComputableInPolyTime.flatten (encList (encPair encNat encRat))).comp hnested
  exact computableInPolyTime_congr hflat fun q => by
    simp [typedGroups, List.flatten_eq_flatMap, List.flatMap_map]

private theorem computableInPolyTime_vecFeasible (bp : BigParams) :
    ComputableInPolyTime
      (fun q : (List ℕ × List Bool) × List ℕ => bp.vecFeasible q.1.1 q.1.2 q.2)
      (encPair (encPair (encList encNat) (encList encBool)) (encList encUnary)) encBool := by
  let encCV := encPair (encList encNat) (encList encBool)
  let encQ := encPair encCV (encList encUnary)
  have hcnts := (ComputableInPolyTime.fst (encList encNat) (encList encBool)).comp
    (ComputableInPolyTime.fst encCV (encList encUnary))
  have hvals := (ComputableInPolyTime.snd (encList encNat) (encList encBool)).comp
    (ComputableInPolyTime.fst encCV (encList encUnary))
  have hv_u := ComputableInPolyTime.snd encCV (encList encUnary)
  have hv_b := (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp hv_u
  have hpart1 := ComputableInPolyTime.allWith
    (test := fun p : Bool × (Bool × ℕ) => decide (p.2.2 = 0) || p.2.1)
    (ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.decide_eq'
        ((ComputableInPolyTime.snd encBool encNat).comp
          (ComputableInPolyTime.snd encBool (encPair encBool encNat)))
        (ComputableInPolyTime.const (encIn := encPair encBool (encPair encBool encNat))
          (encOut := encNat) 0))
      ((ComputableInPolyTime.fst encBool encNat).comp
        (ComputableInPolyTime.snd encBool (encPair encBool encNat))))
    (ComputableInPolyTime.const (encIn := encQ) (encOut := encBool) false)
    ((ComputableInPolyTime.zip encBool encNat).comp (hvals.prod hv_b))
  have hpart2_tau : ComputableInPolyTime
      (fun r : ((List ℕ × List Bool) × List ℕ) × ℕ =>
        decide (((bp.tourTypes.zip r.1.2).map fun p => p.2 * p.1.count r.2).sum =
          r.1.1.1.getD r.2 0))
      (encPair encQ encNat) encBool := by
    let encR := encPair encQ encNat
    have hr1 := ComputableInPolyTime.fst encQ encNat
    have hr2 := ComputableInPolyTime.snd encQ encNat
    have hcnts' := hcnts.comp hr1
    have hvb' := hv_b.comp hr1
    have hzip_tt := (ComputableInPolyTime.zip (encList encNat) encNat).comp
      ((ComputableInPolyTime.const (encIn := encR) (encOut := encList (encList encNat))
        bp.tourTypes).prod hvb')
    have hterm : ComputableInPolyTime
        (fun s : ℕ × (List ℕ × ℕ) => s.2.2 * s.2.1.count s.1)
        (encPair encNat (encPair (encList encNat) encNat)) encNat := by
      have hs1 := ComputableInPolyTime.fst encNat (encPair (encList encNat) encNat)
      have hs21 := (ComputableInPolyTime.fst (encList encNat) encNat).comp
        (ComputableInPolyTime.snd encNat (encPair (encList encNat) encNat))
      have hs22 := (ComputableInPolyTime.snd (encList encNat) encNat).comp
        (ComputableInPolyTime.snd encNat (encPair (encList encNat) encNat))
      have hflt := ComputableInPolyTime.filterWith
        (ComputableInPolyTime.decide_eq'
          (ComputableInPolyTime.snd encNat encNat) (ComputableInPolyTime.fst encNat encNat))
        hs1 hs21
      have hcnt_tau := ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length_list encNat).comp hflt)
      refine computableInPolyTime_congr
        (ComputableInPolyTime.binary_mul' hs22 hcnt_tau) fun s => ?_
      simp only [Function.comp_apply]
      congr 1
      rw [List.count_eq_length_filter]
      congr 1
    have hsum := ComputableInPolyTime.binary_sum.comp
      (ComputableInPolyTime.mapWith hterm hr2 hzip_tt)
    have hget := ComputableInPolyTime.listGetD_binary (encA := encNat) (encL := encList encNat)
      0 hcnts' hr2
    exact computableInPolyTime_congr (ComputableInPolyTime.decide_eq' hsum hget) fun _ => by
      simp
  have hpart2 := ComputableInPolyTime.allWith hpart2_tau
    (ComputableInPolyTime.id' (encIn := encQ))
    (ComputableInPolyTime.const (encIn := encQ) (encOut := encList encNat)
      (List.range bp.numTypes))
  exact computableInPolyTime_congr (ComputableInPolyTime.bool_and' hpart1 hpart2) fun _ => by
    simp [vecFeasible]

/-- `algBigTerminals bp` runs in deterministic polynomial time on a multi-tape Turing machine
for every fixed parameter configuration `bp : BigParams`. -/
theorem computableInPolyTime_algBigTerminals (bp : BigParams) :
    ComputableInPolyTime (bp.algBigTerminals) encCVRPInput encCVRPSolution := by
  have hdep := ComputableInPolyTime.fst encRatPoint (encList encTerminal)
  have hterms := ComputableInPolyTime.snd encRatPoint (encList encTerminal)
  have hempty := (ComputableInPolyTime.listIsEmpty' encTerminal).comp hterms
  have hn_u := (ComputableInPolyTime.length_list encTerminal).comp hterms
  have hdminSq := computableInPolyTime_minRatSqDist
  have hle0 := ComputableInPolyTime.bool_not.comp
    (ComputableInPolyTime.rat_lt.comp
      ((ComputableInPolyTime.const (encIn := encCVRPInput) (encOut := encRat) (0 : ℚ)).prod
        hdminSq))
  have hfallback := (ComputableInPolyTime.map
    ((ComputableInPolyTime.cons encNat).comp
      ((ComputableInPolyTime.unary_to_binary).prod
        (ComputableInPolyTime.const (encIn := encUnary) (encOut := encList encNat) [])))).comp
    (ComputableInPolyTime.unary_range' hn_u)
  have hdminHat := computableInPolyTime_ratSqrtApprox.comp
    ((ComputableInPolyTime.const (encIn := encCVRPInput) (encOut := encNat) bp.rp.sqrtPrec).prod
      hdminSq)
  have hgroups := (computableInPolyTime_typedGroups bp).comp
    ((ComputableInPolyTime.id' (encIn := encCVRPInput)).prod hdminHat)
  have hbuckets := (ComputableInPolyTime.map
    (ComputableInPolyTime.map (ComputableInPolyTime.fst encNat encRat))).comp hgroups
  have hcounts_u := (ComputableInPolyTime.map
    (ComputableInPolyTime.length_list encNat)).comp hbuckets
  have hcounts_b := (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp hcounts_u
  have hdems := (ComputableInPolyTime.map
    ((ComputableInPolyTime.snd encNat encRat).comp
      ((ComputableInPolyTime.headD (encA := encPair encNat encRat)
        (encL := encList (encPair encNat encRat)) (0, 0)).comp
        (ComputableInPolyTime.listReverse (encPair encNat encRat))))).comp hgroups
  have hdems_eq : ComputableInPolyTime
      (fun x => bp.typedDemands x (ratSqrtApprox bp.rp.sqrtPrec (minRatSqDist x)))
      encCVRPInput (encList encRat) :=
    computableInPolyTime_congr hdems fun x => by
      simp only [typedDemands, Function.comp_apply]
      refine List.map_congr_left fun grp _ => ?_
      cases grp using List.reverseRecOn with
      | nil => simp
      | append_singleton xs a => simp
  have hvalids : ComputableInPolyTime
      (fun x => bp.tourTypeValids x (ratSqrtApprox bp.rp.sqrtPrec (minRatSqDist x)))
      encCVRPInput (encList encBool) := by
    have hm := ComputableInPolyTime.mapConst bp.tourTypes
      (encIn := encCVRPInput) (encB := encBool)
      (f := fun x w => decide ((w.map fun τ =>
        (bp.typedDemands x (ratSqrtApprox bp.rp.sqrtPrec (minRatSqDist x))).getD τ 0).sum ≤ 1))
      fun w _ => by
        have hsum := computableInPolyTime_ratSumFixed w
          (fun x τ =>
            (bp.typedDemands x (ratSqrtApprox bp.rp.sqrtPrec (minRatSqDist x))).getD τ 0)
          fun τ _ =>
            ComputableInPolyTime.listGetD_binary (encA := encRat) (encL := encList encRat) 0
              hdems_eq
              (ComputableInPolyTime.const (encIn := encCVRPInput) (encOut := encNat) τ)
        have hnotgt := ComputableInPolyTime.bool_not.comp
          (ComputableInPolyTime.rat_lt.comp
            ((ComputableInPolyTime.const (encIn := encCVRPInput) (encOut := encRat) (1 : ℚ)).prod
              hsum))
        refine computableInPolyTime_congr hnotgt fun x => ?_
        simp only [Function.comp_apply]
        by_cases h : (w.map fun τ =>
            (bp.typedDemands x (ratSqrtApprox bp.rp.sqrtPrec (minRatSqDist x))).getD τ 0).sum ≤ 1
        · simp only [h, not_lt.mpr h, decide_false, Bool.not_false, decide_true]
        · simp only [h, lt_of_not_ge h, decide_true, Bool.not_true, decide_false]
    exact computableInPolyTime_congr hm fun _ => rfl
  have hcosts := (computableInPolyTime_tourTypeCosts bp).comp (hdep.prod hdminHat)
  have hinitV : ComputableInPolyTime
      (fun x => bp.singletonVec
        ((bp.typedBuckets x (ratSqrtApprox bp.rp.sqrtPrec (minRatSqDist x))).map List.length))
      encCVRPInput (encList encUnary) := by
    have hm := ComputableInPolyTime.mapConst bp.tourTypes
      (encIn := encCVRPInput) (encB := encUnary)
      (f := fun x w =>
        if w.length = 1 then
          ((bp.typedBuckets x
            (ratSqrtApprox bp.rp.sqrtPrec (minRatSqDist x))).map List.length).getD (w.headD 0) 0
        else 0)
      fun w _ => by
        by_cases hw : w.length = 1
        · simp only [hw, ↓reduceIte]
          have hget := ComputableInPolyTime.listGetDWithInput hcounts_u
            (ComputableInPolyTime.const (encIn := encCVRPInput) (encOut := encUnary) (w.headD 0)) 0
          exact computableInPolyTime_congr hget fun _ => rfl
        · simp only [hw, ↓reduceIte]
          exact ComputableInPolyTime.const (encIn := encCVRPInput) (encOut := encUnary) 0
    exact computableInPolyTime_congr hm fun _ => rfl
  have hallVecs := (computableInPolyTime_boundedVecs bp.numTourTypes).comp hn_u
  have hvalidVecs := ComputableInPolyTime.filterWith (computableInPolyTime_vecFeasible bp)
    (hcounts_b.prod hvalids) hallVecs
  have hscore : ComputableInPolyTime
      (fun p : RatCVRPInput × List ℕ =>
        vecCost (bp.tourTypeCosts p.1.1 (ratSqrtApprox bp.rp.sqrtPrec (minRatSqDist p.1))) p.2)
      (encPair encCVRPInput (encList encUnary)) encNat := by
    have hc := hcosts.comp (ComputableInPolyTime.fst encCVRPInput (encList encUnary))
    have hv := (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
      (ComputableInPolyTime.snd encCVRPInput (encList encUnary))
    have hzip := (ComputableInPolyTime.zip encNat encNat).comp (hc.prod hv)
    have hprod := (ComputableInPolyTime.map ComputableInPolyTime.binary_mul).comp hzip
    exact computableInPolyTime_congr (ComputableInPolyTime.binary_sum.comp hprod) fun _ => by
      simp [vecCost]
  have hvBest := computableInPolyTime_argminBy
    (encIn := encCVRPInput) (encA := encList encUnary) (encB := encNat)
    (score := fun x v =>
      vecCost (bp.tourTypeCosts x.1 (ratSqrtApprox bp.rp.sqrtPrec (minRatSqDist x))) v)
    (lt := fun a b : ℕ => decide (a < b))
    hvalidVecs hinitV hscore ComputableInPolyTime.binary_lt
  have hzip_best := (ComputableInPolyTime.zip (encList encNat) encUnary).comp
    ((ComputableInPolyTime.const (encIn := encCVRPInput)
      (encOut := encList (encList encNat)) bp.tourTypes).prod hvBest)
  have hrep_step := ComputableInPolyTime.replicate
    (encIn := encPair encBool (encPair (encList encNat) encUnary))
    (encA := encList encNat)
    ((ComputableInPolyTime.snd (encList encNat) encUnary).comp
      (ComputableInPolyTime.snd encBool (encPair (encList encNat) encUnary)))
    ((ComputableInPolyTime.fst (encList encNat) encUnary).comp
      (ComputableInPolyTime.snd encBool (encPair (encList encNat) encUnary)))
  have hchosen := ComputableInPolyTime.flatMapWith hrep_step
    (ComputableInPolyTime.const (encIn := encCVRPInput) (encOut := encBool) false)
    hzip_best
  have hreal := computableInPolyTime_realizeTours.comp (hbuckets.prod hchosen)
  have hfull := hempty.ite
    (ComputableInPolyTime.const (encIn := encCVRPInput) (encOut := encCVRPSolution) [])
    (hle0.ite hfallback hreal)
  refine computableInPolyTime_congr hfull fun x => ?_
  unfold algBigTerminals
  simp only [Function.comp_apply]
  by_cases h1 : x.2.isEmpty = true
  · simp [h1]
  · simp only [h1]
    have hnot : (!(decide ((0 : ℚ) < minRatSqDist x))) = decide (minRatSqDist x ≤ 0) := by
      by_cases h : minRatSqDist x ≤ 0
      · simp [h, not_lt.mpr h]
      · have hgt : (0 : ℚ) < minRatSqDist x := lt_of_not_ge h
        simp [h, hgt]
    rw [hnot]
    by_cases h2 : decide (minRatSqDist x ≤ 0) = true
    · simp [h2]
    · simp only [h2, typedBuckets, List.map_map, Function.comp_def]

end BigParams

end Papers.arxiv_2209_05520
