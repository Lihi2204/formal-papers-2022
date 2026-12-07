module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raoul Müller, Anita Schöbel, Dominic
   Schuhmacher, "Location problems with cutoff", arXiv:2203.00910 (v1),
   https://arxiv.org/abs/2203.00910. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00910.EmptyBarycenter
public import Papers.arxiv_2203_00910.LocalStructure
public import Papers.arxiv_2203_00910.PlanarGeometry

/-!
# Planar Candidate-Set Reductions: Algorithms 1, 2, 3 and Theorems 6, 9, 20

This module formalizes Algorithms 1, 2, and 3 and Theorems 6, 9, and 20
(`MSS_Location_problems.tex:L443`, `L528`, `L954`) of
`arXiv:2203.00910v1` on any two-dimensional strictly convex real normed space `E`:

* Algorithm 1 (`dreznerAlgo`, `dreznerAlgoRaw`) and Theorem 6
  (`dreznerAlgo_correct_and_solverCalls_le`, `dreznerAlgoRaw_correct_of_exists_two_active`):
  solves $\mathrm{Bar}_C(\mathcal{A})$ in at most $4 n (n - 1) = \mathcal{O}(n^2)$ classical
  solver calls.
* Algorithm 2 (`improvedDreznerAlgo`) and Theorem 9
  (`improvedDreznerAlgo_correct_and_solverCalls_le`): accelerates Algorithm 1 via Lemma 8
  facility pruning $(n - m) C \ge \mathcal{Z}_C^*$ while preserving exact optimality and the
  $4 n (n - 1)$ call bound.
* Algorithm 3 (`emptyImprovedDreznerAlgo`, `emptyImprovedDreznerAlgoRaw`) and Theorem 20
  (`emptyImprovedDreznerAlgo_correct_and_solverCalls_le`,
  `emptyImprovedDreznerAlgoRaw_correct_and_solverCalls_le`): solves the extended empty-option
  problem $\mathrm{Bar}_{C,\alpha}(\mathcal{A})$ (`MSS_Location_problems.tex:L245`) in
  $\mathcal{O}(n^2)$ classical solver calls.
-/

public section

open Filter Finset Metric Set Topology

namespace Papers.arxiv_2203_00910

/-! ### 3. Algorithms 1, 2, 3 and Theorems 6, 9, 20 -/

section DreznerAlgorithms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Output of Algorithms 1 and 2: optimal
barycenter $\xi^* \in \mathcal{X}_C^*(\mathcal{A})$, optimal objective value
$\mathcal{Z}_C^*(\mathcal{A})$, and total number of calls made to the classical solver. -/
structure DreznerOutput (E : Type*) where
  /-- Returned cutoff barycenter $\xi^*$. -/
  barycenter : E
  /-- Returned cutoff objective value $\mathcal{Z}_C^*$. -/
  objVal : ℝ
  /-- Number of subset-barycenter solver calls executed. -/
  solverCalls : ℕ

/-- Output of verbatim $\infty$-initialized Algorithm 1 (`dreznerAlgoRaw`,
`MSS_Location_problems.tex:L402`), where `objVal : WithTop ℝ` starts at $\infty$ (`⊤`). -/
structure DreznerRawOutput (E : Type*) where
  /-- Returned cutoff barycenter $\xi^*$. -/
  barycenter : E
  /-- Returned cutoff objective value (`⊤` if never updated from $\infty$). -/
  objVal : WithTop ℝ
  /-- Number of subset-barycenter solver calls executed. -/
  solverCalls : ℕ

/-- Output of Algorithm 3: optimal extended barycenter
$\xi^* \in \mathcal{X}_{C,\alpha}^*(\mathcal{A})$ (`none` = $\emptyset$), optimal objective value
$\mathcal{Z}_{C,\alpha}^*(\mathcal{A})$, and total number of calls made to the classical solver. -/
structure EmptyDreznerOutput (E : Type*) where
  /-- Returned extended barycenter (`none` for $\emptyset$, `some ξ` for $\xi \in E$). -/
  barycenter : Option E
  /-- Returned extended objective value $\mathcal{Z}_{C,\alpha}^*$. -/
  objVal : ℝ
  /-- Number of subset-barycenter solver calls executed. -/
  solverCalls : ℕ

/-- Generic candidate-subset evaluator updating `(bestSol, bestVal, calls)` via a classical
subset-barycenter solver `solveClassic`. -/
noncomputable def evalCandGen {R : Type*} (wrap : E → R) (q C : ℝ) (A : Finset E)
    (solveClassic : Finset E → E) (Sk : Finset E) (best : R × ℝ × ℕ) : R × ℝ × ℕ :=
  if Sk.Nonempty then
    let ξ := solveClassic Sk
    let z := cutoffObj q C A ξ
    if z < best.2.1 then (wrap ξ, z, best.2.2 + 1) else (best.1, best.2.1, best.2.2 + 1)
  else best

/-- Generic four-subset evaluator for a sphere-intersection center $c_k$ (Lines 10–14 of
Algorithm 1). -/
noncomputable def evalCenterGen {R : Type*} (wrap : E → R) (q C : ℝ) (A : Finset E)
    (solveClassic : Finset E → E) (ai aj ck : E) (best : R × ℝ × ℕ) : R × ℝ × ℕ :=
  (fourCandSubsets (activePts q C A ck) ai aj).foldl
    (fun b Sk ↦ evalCandGen wrap q C A solveClassic Sk b) best

/-- Generic pair evaluator for $(a_i, a_j)$ in the Inner Loop of Algorithms 1, 2, and 3. -/
noncomputable def evalPairGen {R : Type*} (wrap : E → R) (q C : ℝ) (A : Finset E)
    (solveClassic : Finset E → E) (ai aj : E) (best : R × ℝ × ℕ) : R × ℝ × ℕ :=
  by classical exact
    if ai ≠ aj ∧ dist ai aj ^ q ≤ 2 ^ q * C then
      let centers := (sphereInterFinset ai aj (C ^ (1 / q))).toList
      centers.foldl (fun b ck ↦ evalCenterGen wrap q C A solveClassic ai aj ck b) best
    else best

/-- Candidate-subset evaluator for verbatim $\infty$-initialized Algorithm 1 (`WithTop ℝ`). -/
noncomputable def evalCandRaw (q C : ℝ) (A : Finset E) (solveClassic : Finset E → E)
    (Sk : Finset E) (best : E × WithTop ℝ × ℕ) : E × WithTop ℝ × ℕ :=
  if Sk.Nonempty then
    let ξ := solveClassic Sk
    let z : WithTop ℝ := (cutoffObj q C A ξ : ℝ)
    if z < best.2.1 then (ξ, z, best.2.2 + 1) else (best.1, best.2.1, best.2.2 + 1)
  else best

/-- Four-subset evaluator for verbatim $\infty$-initialized Algorithm 1. -/
noncomputable def evalCenterRaw (q C : ℝ) (A : Finset E) (solveClassic : Finset E → E)
    (ai aj ck : E) (best : E × WithTop ℝ × ℕ) : E × WithTop ℝ × ℕ :=
  (fourCandSubsets (activePts q C A ck) ai aj).foldl
    (fun b Sk ↦ evalCandRaw q C A solveClassic Sk b) best

/-- Pair evaluator for verbatim $\infty$-initialized Algorithm 1. -/
noncomputable def evalPairRaw (q C : ℝ) (A : Finset E) (solveClassic : Finset E → E)
    (ai aj : E) (best : E × WithTop ℝ × ℕ) : E × WithTop ℝ × ℕ :=
  by classical exact
    if ai ≠ aj ∧ dist ai aj ^ q ≤ 2 ^ q * C then
      let centers := (sphereInterFinset ai aj (C ^ (1 / q))).toList
      centers.foldl (fun b ck ↦ evalCenterRaw q C A solveClassic ai aj ck b) best
    else best

/-- Unpruned outer/inner loop of verbatim $\infty$-initialized Algorithm 1. -/
noncomputable def dreznerLoopRaw (q C : ℝ) (A : Finset E) (solveClassic : Finset E → E) :
    List E → E × WithTop ℝ × ℕ → E × WithTop ℝ × ℕ
  | [], best => best
  | ai :: rest, best =>
    let best' := rest.foldl (fun b aj ↦ evalPairRaw q C A solveClassic ai aj b) best
    dreznerLoopRaw q C A solveClassic rest best'

/-- Verbatim Algorithm 1 (`MSS_Location_problems.tex:L402`, line 1:
$\xi^* \leftarrow a_1$, $\mathcal{Z}_C^* \leftarrow \infty$). -/
noncomputable def dreznerAlgoRaw (q C : ℝ) {A : Finset E} (hA : A.Nonempty)
    (solveClassic : Finset E → E) : DreznerRawOutput E :=
  by classical exact
    let a₁ := hA.choose
    let res := dreznerLoopRaw q C A solveClassic A.toList (a₁, ⊤, 0)
    { barycenter := res.1, objVal := res.2.1, solverCalls := res.2.2 }

/-- Unpruned outer/inner loop of Algorithm 1. -/
noncomputable def dreznerLoop (q C : ℝ) (A : Finset E) (solveClassic : Finset E → E) :
    List E → E × ℝ × ℕ → E × ℝ × ℕ
  | [], best => best
  | ai :: rest, best =>
    let best' := rest.foldl (fun b aj ↦ evalPairGen id q C A solveClassic ai aj b) best
    dreznerLoop q C A solveClassic rest best'

/-- Pruned outer/inner loop shared by Algorithms 2 and 3. -/
noncomputable def prunedDreznerLoopGen {R : Type*} (wrap : E → R) (q C : ℝ) (A : Finset E)
    (solveClassic : Finset E → E) : List E → R × ℝ × ℕ → Finset E → R × ℝ × ℕ
  | [], best, _ => best
  | ai :: rest, best, B =>
    let m := (activePts q (2 ^ q * C) B ai).card
    @ite _ (best.2.1 ≤ ((A.card - m : ℕ) : ℝ) * C) (by classical infer_instance)
      (prunedDreznerLoopGen wrap q C A solveClassic rest best (by classical exact B.erase ai))
      (let best' := rest.foldl (fun b aj ↦ evalPairGen wrap q C A solveClassic ai aj b) best
       prunedDreznerLoopGen wrap q C A solveClassic rest best' B)

/-- Algorithm 1 (`MSS_Location_problems.tex:L396`), initialized at `(a₁, f_C(a₁, A))` so the case
$|\mathrm{active}_C(\xi^*)| = 1$ is handled uniformly alongside $|\mathrm{active}_C(\xi^*)| \ge 2$.
-/
noncomputable def dreznerAlgo (q C : ℝ) {A : Finset E} (hA : A.Nonempty)
    (solveClassic : Finset E → E) : DreznerOutput E :=
  by classical exact
    let a₁ := hA.choose
    let res := dreznerLoop q C A solveClassic A.toList (a₁, cutoffObj q C A a₁, 0)
    { barycenter := res.1, objVal := res.2.1, solverCalls := res.2.2 }

/-- Algorithm 2 (`MSS_Location_problems.tex:L506`): Drezner's planar algorithm accelerated by
Lemma 8 facility pruning. -/
noncomputable def improvedDreznerAlgo (q C : ℝ) {A : Finset E} (hA : A.Nonempty)
    (solveClassic : Finset E → E) : DreznerOutput E :=
  by classical exact
    let a₁ := hA.choose
    let res := prunedDreznerLoopGen id q C A solveClassic A.toList (a₁, cutoffObj q C A a₁, 0) A
    { barycenter := res.1, objVal := res.2.1, solverCalls := res.2.2 }

/-- Raw-initialization Algorithm 3 (`MSS_Location_problems.tex:L939`, Line 1 verbatim:
$\xi^* \leftarrow \emptyset$, $\mathcal{Z}_{C,\alpha}^* \leftarrow n \alpha C$), optimal for all
$0 \le \alpha \le \frac{n - 1}{n}$. -/
noncomputable def emptyImprovedDreznerAlgoRaw (q C α : ℝ) (A : Finset E)
    (solveClassic : Finset E → E) : EmptyDreznerOutput E :=
  by classical exact
    let z0 := (A.card : ℝ) * (α * C)
    let res := prunedDreznerLoopGen some q C A solveClassic A.toList (none, z0, 0) A
    { barycenter := res.1, objVal := res.2.1, solverCalls := res.2.2 }

/-- Repaired Algorithm 3 (`MSS_Location_problems.tex:L934`), initializing with the better of
$\emptyset$ ($n \alpha C$) and `some a₁` ($f_C(a_1, \mathcal{A})$) so
$\mathrm{Bar}_{C,\alpha}(\mathcal{A})$ is solved across all $\alpha \ge 0$. -/
noncomputable def emptyImprovedDreznerAlgo (q C α : ℝ) {A : Finset E} (hA : A.Nonempty)
    (solveClassic : Finset E → E) : EmptyDreznerOutput E :=
  by classical exact
    let a₁ := hA.choose
    let zNone := (A.card : ℝ) * (α * C)
    let zOne := cutoffObj q C A a₁
    let init : Option E × ℝ × ℕ := if zOne < zNone then (some a₁, zOne, 0) else (none, zNone, 0)
    let res := prunedDreznerLoopGen some q C A solveClassic A.toList init A
    { barycenter := res.1, objVal := res.2.1, solverCalls := res.2.2 }

end DreznerAlgorithms

section DreznerProofs

variable {E : Type*} [NormedAddCommGroup E]

/-! #### Shared Invariant, Call-Count, and Hitting Lemmas -/

private lemma evalCandGen_props {R : Type*} (wrap : E → R) (objR : R → ℝ)
    {q C : ℝ} {A : Finset E} (hwrap : ∀ x : E, objR (wrap x) = cutoffObj q C A x)
    (solveClassic : Finset E → E) (Sk : Finset E) (best : R × ℝ × ℕ)
    (hinv : best.2.1 = objR best.1) :
    let out := evalCandGen wrap q C A solveClassic Sk best
    out.2.1 = objR out.1 ∧ out.2.1 ≤ best.2.1 ∧ out.2.2 ≤ best.2.2 + 1 := by
  dsimp [evalCandGen]
  split_ifs with hne hlt
  · exact ⟨(hwrap _).symm, hlt.le, le_rfl⟩
  · exact ⟨hinv, le_rfl, le_rfl⟩
  · exact ⟨hinv, le_rfl, Nat.le_succ _⟩

private lemma evalCandGen_hits {R : Type*} (wrap : E → R) {q C : ℝ} (hC : 0 ≤ C) {A : Finset E}
    (solveClassic : Finset E → E)
    (hsolve : ∀ B : Finset E, B.Nonempty → B ⊆ A → solveClassic B ∈ optSol q B)
    (Sk : Finset E) (best : R × ℝ × ℕ) (hSk_ne : Sk.Nonempty) (hSk_sub : Sk ⊆ A)
    {ξ_opt : E} (hξ_opt : ξ_opt ∈ cutoffOptSol q C A) (hact : activePts q C A ξ_opt = Sk) :
    (evalCandGen wrap q C A solveClassic Sk best).2.1 ≤ cutoffOptVal q C A := by
  have hsol_Sk : solveClassic Sk ∈ optSol q Sk := hsolve Sk hSk_ne hSk_sub
  have hsol_cut : solveClassic Sk ∈ cutoffOptSol q C A :=
    optSol_activePts_subset_cutoffOptSol hξ_opt (hact.symm ▸ hsol_Sk)
  have hval : cutoffObj q C A (solveClassic Sk) = cutoffOptVal q C A :=
    (mem_cutoffOptSol_iff_eq_cutoffOptVal hC q A _).mp hsol_cut
  dsimp [evalCandGen]
  simp only [hSk_ne, ↓reduceIte]
  split_ifs with hlt
  · exact hval.le
  · linarith

private lemma foldl_evalCandGen_props {R : Type*} (wrap : E → R) (objR : R → ℝ)
    {q C : ℝ} {A : Finset E} (hwrap : ∀ x : E, objR (wrap x) = cutoffObj q C A x)
    (solveClassic : Finset E → E) :
    ∀ (L : List (Finset E)) (best : R × ℝ × ℕ),
      best.2.1 = objR best.1 →
      let out := L.foldl (fun b Sk ↦ evalCandGen wrap q C A solveClassic Sk b) best
      out.2.1 = objR out.1 ∧ out.2.1 ≤ best.2.1 ∧ out.2.2 ≤ best.2.2 + L.length := by
  intro L
  induction L with
  | nil => intro best hinv; exact ⟨hinv, le_rfl, by simp⟩
  | cons Sk rest ih =>
    intro best hinv
    obtain ⟨h1, h2, h3⟩ := evalCandGen_props wrap objR hwrap solveClassic Sk best hinv
    obtain ⟨g1, g2, g3⟩ := ih _ h1
    exact ⟨g1, g2.trans h2, by simp only [List.foldl_cons, List.length_cons]; omega⟩

private lemma foldl_evalCandGen_hits {R : Type*} (wrap : E → R) (objR : R → ℝ)
    {q C : ℝ} (hC : 0 ≤ C) {A : Finset E} (hwrap : ∀ x : E, objR (wrap x) = cutoffObj q C A x)
    (solveClassic : Finset E → E)
    (hsolve : ∀ B : Finset E, B.Nonempty → B ⊆ A → solveClassic B ∈ optSol q B) :
    ∀ (L : List (Finset E)) (best : R × ℝ × ℕ),
      best.2.1 = objR best.1 →
      ∀ {Sk : Finset E}, Sk ∈ L → Sk.Nonempty → Sk ⊆ A →
      ∀ {ξ_opt : E}, ξ_opt ∈ cutoffOptSol q C A → activePts q C A ξ_opt = Sk →
        (L.foldl (fun b S ↦ evalCandGen wrap q C A solveClassic S b) best).2.1 ≤
          cutoffOptVal q C A := by
  intro L
  induction L with
  | nil => intro _ _ _ hmem; simp at hmem
  | cons S0 rest ih =>
    intro best hinv Sk hmem hSk_ne hSk_sub ξ_opt hξ_opt hact
    obtain ⟨h1, _, _⟩ := evalCandGen_props wrap objR hwrap solveClassic S0 best hinv
    rcases List.mem_cons.mp hmem with rfl | hmem_rest
    · have hhit := evalCandGen_hits wrap hC solveClassic hsolve Sk best hSk_ne hSk_sub hξ_opt hact
      obtain ⟨_, g2, _⟩ := foldl_evalCandGen_props wrap objR hwrap solveClassic rest _ h1
      exact g2.trans hhit
    · exact ih _ h1 hmem_rest hSk_ne hSk_sub hξ_opt hact

private lemma evalCenterGen_props {R : Type*} (wrap : E → R) (objR : R → ℝ)
    {q C : ℝ} {A : Finset E} (hwrap : ∀ x : E, objR (wrap x) = cutoffObj q C A x)
    (solveClassic : Finset E → E) (ai aj ck : E) (best : R × ℝ × ℕ)
    (hinv : best.2.1 = objR best.1) :
    let out := evalCenterGen wrap q C A solveClassic ai aj ck best
    out.2.1 = objR out.1 ∧ out.2.1 ≤ best.2.1 ∧ out.2.2 ≤ best.2.2 + 4 := by
  simpa [evalCenterGen, length_fourCandSubsets] using foldl_evalCandGen_props wrap objR hwrap
    solveClassic (fourCandSubsets (activePts q C A ck) ai aj) best hinv

private lemma foldl_evalCenterGen_props {R : Type*} (wrap : E → R) (objR : R → ℝ)
    {q C : ℝ} {A : Finset E} (hwrap : ∀ x : E, objR (wrap x) = cutoffObj q C A x)
    (solveClassic : Finset E → E) (ai aj : E) :
    ∀ (cs : List E) (best : R × ℝ × ℕ),
      best.2.1 = objR best.1 →
      let out := cs.foldl (fun b ck ↦ evalCenterGen wrap q C A solveClassic ai aj ck b) best
      out.2.1 = objR out.1 ∧ out.2.1 ≤ best.2.1 ∧ out.2.2 ≤ best.2.2 + 4 * cs.length := by
  intro cs
  induction cs with
  | nil => intro best hinv; exact ⟨hinv, le_rfl, by simp⟩
  | cons ck rest ih =>
    intro best hinv
    obtain ⟨h1, h2, h3⟩ := evalCenterGen_props wrap objR hwrap solveClassic ai aj ck best hinv
    obtain ⟨g1, g2, g3⟩ := ih _ h1
    exact ⟨g1, g2.trans h2, by simp only [List.foldl_cons, List.length_cons]; omega⟩

private lemma foldl_evalCenterGen_hits {R : Type*} (wrap : E → R) (objR : R → ℝ)
    {q C : ℝ} (hq : 0 < q) (hC : 0 < C) {A : Finset E} (hA : A.Nonempty)
    (hwrap : ∀ x : E, objR (wrap x) = cutoffObj q C A x)
    (solveClassic : Finset E → E)
    (hsolve : ∀ B : Finset E, B.Nonempty → B ⊆ A → solveClassic B ∈ optSol q B)
    (ai aj : E) :
    ∀ (cs : List E) (best : R × ℝ × ℕ),
      best.2.1 = objR best.1 →
      ∀ {c ξ_opt : E}, c ∈ cs → ξ_opt ∈ cutoffOptSol q C A →
      activePts q C A ξ_opt ∈ fourCandSubsets (activePts q C A c) ai aj →
        (cs.foldl (fun b ck ↦ evalCenterGen wrap q C A solveClassic ai aj ck b) best).2.1 ≤
          cutoffOptVal q C A := by
  intro cs
  induction cs with
  | nil => intro _ _ _ _ hc; simp at hc
  | cons c0 rest ih =>
    intro best hinv c ξ_opt hc_mem hξ_opt hfour
    obtain ⟨h1, _, _⟩ := evalCenterGen_props wrap objR hwrap solveClassic ai aj c0 best hinv
    rcases List.mem_cons.mp hc_mem with rfl | hc_rest
    · set Sk := activePts q C A ξ_opt
      have hSk_ne : Sk.Nonempty := activePts_nonempty_of_mem_cutoffOptSol hq hC hA hξ_opt
      have hSk_sub : Sk ⊆ A := activePts_subset q C A ξ_opt
      have hhit :
          (evalCenterGen wrap q C A solveClassic ai aj c best).2.1 ≤ cutoffOptVal q C A := by
        simpa [evalCenterGen] using
          foldl_evalCandGen_hits wrap objR hC.le hwrap solveClassic hsolve
            (fourCandSubsets (activePts q C A c) ai aj) best hinv hfour hSk_ne hSk_sub hξ_opt rfl
      obtain ⟨_, g2, _⟩ := foldl_evalCenterGen_props wrap objR hwrap solveClassic ai aj rest _ h1
      exact g2.trans hhit
    · exact ih _ h1 hc_rest hξ_opt hfour

variable [NormedSpace ℝ E]

private lemma evalPairGen_props [FiniteDimensional ℝ E] [StrictConvexSpace ℝ E]
    (hdim : Module.finrank ℝ E = 2) {R : Type*} (wrap : E → R) (objR : R → ℝ)
    {q C : ℝ} (hC : 0 < C) {A : Finset E} (hwrap : ∀ x : E, objR (wrap x) = cutoffObj q C A x)
    (solveClassic : Finset E → E) (ai aj : E) (best : R × ℝ × ℕ)
    (hinv : best.2.1 = objR best.1) :
    let out := evalPairGen wrap q C A solveClassic ai aj best
    out.2.1 = objR out.1 ∧ out.2.1 ≤ best.2.1 ∧ out.2.2 ≤ best.2.2 + 8 := by
  classical
  dsimp [evalPairGen]
  split_ifs with hguard
  · have hr_pos : 0 < C ^ (1 / q) := Real.rpow_pos_of_pos hC (1 / q)
    have hlen : (sphereInterFinset ai aj (C ^ (1 / q))).toList.length ≤ 2 := by
      rw [Finset.length_toList]
      exact card_sphereInterFinset_le_two hdim hguard.1 hr_pos
    obtain ⟨g1, g2, g3⟩ := foldl_evalCenterGen_props wrap objR hwrap solveClassic ai aj _ best hinv
    exact ⟨g1, g2, by omega⟩
  · exact ⟨hinv, le_rfl, by omega⟩

private lemma foldl_evalPairGen_props [FiniteDimensional ℝ E] [StrictConvexSpace ℝ E]
    (hdim : Module.finrank ℝ E = 2) {R : Type*} (wrap : E → R) (objR : R → ℝ)
    {q C : ℝ} (hC : 0 < C) {A : Finset E} (hwrap : ∀ x : E, objR (wrap x) = cutoffObj q C A x)
    (solveClassic : Finset E → E) (ai : E) :
    ∀ (rest : List E) (best : R × ℝ × ℕ),
      best.2.1 = objR best.1 →
      let out := rest.foldl (fun b aj ↦ evalPairGen wrap q C A solveClassic ai aj b) best
      out.2.1 = objR out.1 ∧ out.2.1 ≤ best.2.1 ∧ out.2.2 ≤ best.2.2 + 8 * rest.length := by
  intro rest
  induction rest with
  | nil => intro best hinv; exact ⟨hinv, le_rfl, by simp⟩
  | cons aj tail ih =>
    intro best hinv
    obtain ⟨h1, h2, h3⟩ :=
      evalPairGen_props hdim wrap objR hC hwrap solveClassic ai aj best hinv
    obtain ⟨g1, g2, g3⟩ := ih _ h1
    exact ⟨g1, g2.trans h2, by simp only [List.foldl_cons, List.length_cons]; omega⟩

private lemma foldl_evalPairGen_hits [FiniteDimensional ℝ E] [StrictConvexSpace ℝ E]
    (hdim : Module.finrank ℝ E = 2) {R : Type*} (wrap : E → R) (objR : R → ℝ)
    {q C : ℝ} (hq : 0 < q) (hC : 0 < C) {A : Finset E} (hA : A.Nonempty)
    (hwrap : ∀ x : E, objR (wrap x) = cutoffObj q C A x)
    (solveClassic : Finset E → E)
    (hsolve : ∀ B : Finset E, B.Nonempty → B ⊆ A → solveClassic B ∈ optSol q B)
    (ai : E) :
    ∀ (rest : List E) (best : R × ℝ × ℕ),
      best.2.1 = objR best.1 →
      ∀ {aj p₁ p₂ c ξ_opt : E}, aj ∈ rest →
      ((ai = p₁ ∧ aj = p₂) ∨ (ai = p₂ ∧ aj = p₁)) →
      p₁ ≠ p₂ → dist p₁ p₂ ^ q ≤ 2 ^ q * C →
      c ∈ Metric.sphere p₁ (C ^ (1 / q)) ∩ Metric.sphere p₂ (C ^ (1 / q)) →
      ξ_opt ∈ cutoffOptSol q C A →
      activePts q C A ξ_opt ∈ fourCandSubsets (activePts q C A c) p₁ p₂ →
        (rest.foldl (fun b x ↦ evalPairGen wrap q C A solveClassic ai x b) best).2.1 ≤
          cutoffOptVal q C A := by
  classical
  intro rest
  induction rest with
  | nil => intro _ _ _ _ _ _ _ haj; simp at haj
  | cons a0 tail ih =>
    intro best hinv aj p₁ p₂ c ξ_opt haj hsymm hp_ne hpow hc_sph hξ_opt hfour
    obtain ⟨h1, _, _⟩ :=
      evalPairGen_props hdim wrap objR hC hwrap solveClassic ai a0 best hinv
    rcases List.mem_cons.mp haj with rfl | haj_tail
    · have hr_pos : 0 < C ^ (1 / q) := Real.rpow_pos_of_pos hC (1 / q)
      have hai_ne : ai ≠ aj := by
        rcases hsymm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hp_ne
        · exact hp_ne.symm
      have hd_guard : dist ai aj ^ q ≤ 2 ^ q * C := by
        rcases hsymm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hpow
        · rwa [dist_comm]
      have hc_mem : c ∈ (sphereInterFinset ai aj (C ^ (1 / q))).toList := by
        rw [Finset.mem_toList, mem_sphereInterFinset_iff hdim hai_ne hr_pos]
        rcases hsymm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hc_sph
        · exact ⟨hc_sph.2, hc_sph.1⟩
      have hfour_ij : activePts q C A ξ_opt ∈ fourCandSubsets (activePts q C A c) ai aj := by
        rcases hsymm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hfour
        · exact mem_fourCandSubsets_symm hfour
      have hpair_hit :
          (evalPairGen wrap q C A solveClassic ai aj best).2.1 ≤ cutoffOptVal q C A := by
        have hcond : ai ≠ aj ∧ dist ai aj ^ q ≤ 2 ^ q * C := ⟨hai_ne, hd_guard⟩
        dsimp [evalPairGen]
        simp only [hcond]
        exact foldl_evalCenterGen_hits wrap objR hq hC hA hwrap solveClassic hsolve ai aj _ best
          hinv hc_mem hξ_opt hfour_ij
      obtain ⟨_, g2, _⟩ :=
        foldl_evalPairGen_props hdim wrap objR hC hwrap solveClassic ai tail _ h1
      exact g2.trans hpair_hit
    · exact ih _ h1 haj_tail hsymm hp_ne hpow hc_sph hξ_opt hfour

private lemma mul_pair_step_eq (m : ℕ) :
    8 * m + 4 * m * (m - 1) = 4 * (m + 1) * m := by
  cases m with
  | zero => rfl
  | succ k =>
    simp only [Nat.add_sub_cancel]
    ring

private lemma dreznerLoop_props [FiniteDimensional ℝ E] [StrictConvexSpace ℝ E]
    (hdim : Module.finrank ℝ E = 2) {q C : ℝ} (hC : 0 < C) (A : Finset E)
    (solveClassic : Finset E → E) :
    ∀ (pts : List E) (best : E × ℝ × ℕ),
      best.2.1 = cutoffObj q C A best.1 →
      let out := dreznerLoop q C A solveClassic pts best
      out.2.1 = cutoffObj q C A out.1 ∧ out.2.1 ≤ best.2.1 ∧
        out.2.2 ≤ best.2.2 + 4 * pts.length * (pts.length - 1) := by
  intro pts
  induction pts with
  | nil =>
    intro best hinv
    dsimp [dreznerLoop]
    exact ⟨hinv, le_rfl, by simp⟩
  | cons ai rest ih =>
    intro best hinv
    obtain ⟨h1, h2, h3⟩ :=
      foldl_evalPairGen_props hdim id (cutoffObj q C A) hC (fun _ ↦ rfl) solveClassic ai rest
        best hinv
    obtain ⟨g1, g2, g3⟩ := ih _ h1
    have hstep := mul_pair_step_eq rest.length
    dsimp [dreznerLoop]
    exact ⟨g1, g2.trans h2, by omega⟩

private lemma dreznerLoop_hits [FiniteDimensional ℝ E] [StrictConvexSpace ℝ E]
    (hdim : Module.finrank ℝ E = 2) {q C : ℝ} (hq : 0 < q) (hC : 0 < C)
    {A : Finset E} (hA : A.Nonempty) (solveClassic : Finset E → E)
    (hsolve : ∀ B : Finset E, B.Nonempty → B ⊆ A → solveClassic B ∈ optSol q B) :
    ∀ (pts : List E) (best : E × ℝ × ℕ),
      pts.Nodup →
      best.2.1 = cutoffObj q C A best.1 →
      ∀ {p₁ p₂ c ξ_opt : E}, p₁ ∈ pts → p₂ ∈ pts → p₁ ≠ p₂ →
      dist p₁ p₂ ^ q ≤ 2 ^ q * C →
      c ∈ Metric.sphere p₁ (C ^ (1 / q)) ∩ Metric.sphere p₂ (C ^ (1 / q)) →
      ξ_opt ∈ cutoffOptSol q C A →
      activePts q C A ξ_opt ∈ fourCandSubsets (activePts q C A c) p₁ p₂ →
        (dreznerLoop q C A solveClassic pts best).2.1 ≤ cutoffOptVal q C A := by
  intro pts
  induction pts with
  | nil => intro _ _ _ _ _ _ _ hp₁; simp at hp₁
  | cons ai rest ih =>
    intro best hnodup hinv p₁ p₂ c ξ_opt hp₁ hp₂ hp_ne hpow hc_sph hξ_opt hfour
    obtain ⟨hai_not, hrest_nodup⟩ := List.nodup_cons.mp hnodup
    obtain ⟨h1, _, _⟩ :=
      foldl_evalPairGen_props hdim id (cutoffObj q C A) hC (fun _ ↦ rfl) solveClassic ai rest
        best hinv
    rcases List.mem_cons.mp hp₁ with rfl | hp₁_rest
    · have hp₂_rest : p₂ ∈ rest := (List.mem_cons.mp hp₂).resolve_left hp_ne.symm
      have hhit := foldl_evalPairGen_hits hdim id (cutoffObj q C A) hq hC hA (fun _ ↦ rfl)
        solveClassic hsolve p₁ rest best hinv hp₂_rest (Or.inl ⟨rfl, rfl⟩) hp_ne hpow hc_sph
        hξ_opt hfour
      obtain ⟨_, g2, _⟩ := dreznerLoop_props hdim hC A solveClassic rest _ h1
      exact g2.trans hhit
    · rcases List.mem_cons.mp hp₂ with rfl | hp₂_rest
      · have hhit := foldl_evalPairGen_hits hdim id (cutoffObj q C A) hq hC hA (fun _ ↦ rfl)
          solveClassic hsolve p₂ rest best hinv hp₁_rest (Or.inr ⟨rfl, rfl⟩) hp_ne hpow hc_sph
          hξ_opt hfour
        obtain ⟨_, g2, _⟩ := dreznerLoop_props hdim hC A solveClassic rest _ h1
        exact g2.trans hhit
      · exact ih _ hrest_nodup h1 hp₁_rest hp₂_rest hp_ne hpow hc_sph hξ_opt hfour

omit [NormedSpace ℝ E] in
/-- Key pruning bound for Algorithms 2 and 3: whenever a ball of radius $C^{1/q}$ around `center`
contains both `ai` and all of $\mathrm{active}_C(\xi_{\mathrm{opt}}) \subseteq B$, the count $m$
of points in $B$ within $2^q C$ of `ai` satisfies $(n - m) C \le f_C(\xi_{\mathrm{opt}}, A)$. -/
private lemma sub_filter_card_mul_le_cutoffObj {q C : ℝ} (hq : 0 < q) (hC : 0 < C)
    (A B : Finset E) (ai center ξ_opt : E) (hsub_B : activePts q C A ξ_opt ⊆ B)
    (hai_c : dist center ai ≤ C ^ (1 / q))
    (hact_c : ∀ a ∈ activePts q C A ξ_opt, dist center a ≤ C ^ (1 / q)) :
    let m := (activePts q (2 ^ q * C) B ai).card
    ((A.card - m : ℕ) : ℝ) * C ≤ cutoffObj q C A ξ_opt := by
  intro m
  have hsub_flt : activePts q C A ξ_opt ⊆ activePts q (2 ^ q * C) B ai := by
    intro a ha
    refine mem_activePts_iff.mpr ⟨hsub_B ha, ?_⟩
    have htri : dist ai a ≤ 2 * C ^ (1 / q) := by
      calc dist ai a ≤ dist ai center + dist center a := dist_triangle _ _ _
        _ = dist center ai + dist center a := by rw [dist_comm ai center]
        _ ≤ 2 * C ^ (1 / q) := by linarith [hact_c a ha]
    calc dist ai a ^ q ≤ (2 * C ^ (1 / q)) ^ q := Real.rpow_le_rpow dist_nonneg htri hq.le
      _ = 2 ^ q * (C ^ (1 / q)) ^ q := Real.mul_rpow (by norm_num) (Real.rpow_nonneg hC.le _)
      _ = 2 ^ q * C := by rw [← Real.rpow_mul hC.le, one_div_mul_cancel hq.ne', Real.rpow_one]
  have hcard_le : (activePts q C A ξ_opt).card ≤ m := Finset.card_le_card hsub_flt
  have hsum_card := card_activePts_add_card_constPts q C A ξ_opt
  have hconst_ge : A.card - m ≤ (constPts q C A ξ_opt).card := by omega
  have hconst_r : ((A.card - m : ℕ) : ℝ) ≤ (constPts q C A ξ_opt).card := by
    exact_mod_cast hconst_ge
  have heq := cutoffObj_eq_barycenterObj_activePts_add q C A ξ_opt
  have hnn := barycenterObj_nonneg q (activePts q C A ξ_opt) ξ_opt
  have hmul : ((A.card - m : ℕ) : ℝ) * C ≤ (constPts q C A ξ_opt).card * C :=
    mul_le_mul_of_nonneg_right hconst_r hC.le
  linarith

private lemma prunedDreznerLoopGen_props [FiniteDimensional ℝ E] [StrictConvexSpace ℝ E]
    (hdim : Module.finrank ℝ E = 2) {R : Type*} (wrap : E → R) (objR : R → ℝ)
    {q C : ℝ} (hC : 0 < C) {A : Finset E} (hwrap : ∀ x : E, objR (wrap x) = cutoffObj q C A x)
    (solveClassic : Finset E → E) :
    ∀ (pts : List E) (best : R × ℝ × ℕ) (B : Finset E),
      best.2.1 = objR best.1 →
      let out := prunedDreznerLoopGen wrap q C A solveClassic pts best B
      out.2.1 = objR out.1 ∧ out.2.1 ≤ best.2.1 ∧
        out.2.2 ≤ best.2.2 + 4 * pts.length * (pts.length - 1) := by
  classical
  intro pts
  induction pts with
  | nil =>
    intro best B hinv
    dsimp [prunedDreznerLoopGen]
    exact ⟨hinv, le_rfl, by simp⟩
  | cons ai rest ih =>
    intro best B hinv
    dsimp [prunedDreznerLoopGen]
    split_ifs with hprune
    · obtain ⟨g1, g2, g3⟩ := ih best (B.erase ai) hinv
      have hstep := mul_pair_step_eq rest.length
      exact ⟨g1, g2, by omega⟩
    · obtain ⟨h1, h2, h3⟩ :=
        foldl_evalPairGen_props hdim wrap objR hC hwrap solveClassic ai rest best hinv
      obtain ⟨g1, g2, g3⟩ := ih _ B h1
      have hstep := mul_pair_step_eq rest.length
      exact ⟨g1, g2.trans h2, by omega⟩

private lemma prunedDreznerLoopGen_hits [FiniteDimensional ℝ E] [StrictConvexSpace ℝ E]
    (hdim : Module.finrank ℝ E = 2) {R : Type*} (wrap : E → R) (objR : R → ℝ)
    {q C : ℝ} (hq : 0 < q) (hC : 0 < C) {A : Finset E} (hA : A.Nonempty)
    (hwrap : ∀ x : E, objR (wrap x) = cutoffObj q C A x)
    (solveClassic : Finset E → E)
    (hsolve : ∀ B : Finset E, B.Nonempty → B ⊆ A → solveClassic B ∈ optSol q B) :
    ∀ (pts : List E) (best : R × ℝ × ℕ) (B : Finset E),
      pts.Nodup →
      best.2.1 = objR best.1 →
      ∀ {p₁ p₂ c ξ_opt : E}, p₁ ∈ pts → p₂ ∈ pts → p₁ ≠ p₂ →
      dist p₁ p₂ ^ q ≤ 2 ^ q * C →
      c ∈ Metric.sphere p₁ (C ^ (1 / q)) ∩ Metric.sphere p₂ (C ^ (1 / q)) →
      ξ_opt ∈ cutoffOptSol q C A →
      activePts q C A ξ_opt ⊆ B →
      activePts q C A ξ_opt ⊆ activePts q C A c →
      activePts q C A ξ_opt ∈ fourCandSubsets (activePts q C A c) p₁ p₂ →
        (prunedDreznerLoopGen wrap q C A solveClassic pts best B).2.1 ≤ cutoffOptVal q C A := by
  classical
  intro pts
  induction pts with
  | nil => intro _ _ _ _ _ _ _ _ hp₁; simp at hp₁
  | cons ai rest ih =>
    intro best B hnodup hinv p₁ p₂ c ξ_opt hp₁ hp₂ hp_ne hpow hc_sph hξ_opt hsubB hsubC hfour
    obtain ⟨_, hrest_nodup⟩ := List.nodup_cons.mp hnodup
    by_cases halready : best.2.1 ≤ cutoffOptVal q C A
    · obtain ⟨_, g2, _⟩ :=
        prunedDreznerLoopGen_props hdim wrap objR hC hwrap solveClassic (ai :: rest) best B hinv
      exact g2.trans halready
    · push Not at halready
      have hξ_val : cutoffObj q C A ξ_opt = cutoffOptVal q C A :=
        (mem_cutoffOptSol_iff_eq_cutoffOptVal hC.le q A ξ_opt).mp hξ_opt
      have hact_c : ∀ a ∈ activePts q C A ξ_opt, dist c a ≤ C ^ (1 / q) := fun a ha ↦
        (dist_rpow_le_iff hq hC.le c a).mp (mem_activePts_iff.mp (hsubC ha)).2
      dsimp [prunedDreznerLoopGen]
      split_ifs with hprune
      · -- ai was pruned: neither p₁ nor p₂ can be ai, and ai ∉ activePts q C A ξ_opt!
        have hai_ne_p₁ : ai ≠ p₁ := by
          intro heq
          have hc1 : dist c ai ≤ C ^ (1 / q) := by
            rw [heq]; exact (mem_sphere.mp hc_sph.1).le
          have hle := sub_filter_card_mul_le_cutoffObj hq hC A B ai c ξ_opt hsubB hc1 hact_c
          dsimp only at hle
          linarith
        have hai_ne_p₂ : ai ≠ p₂ := by
          intro heq
          have hc2 : dist c ai ≤ C ^ (1 / q) := by
            rw [heq]; exact (mem_sphere.mp hc_sph.2).le
          have hle := sub_filter_card_mul_le_cutoffObj hq hC A B ai c ξ_opt hsubB hc2 hact_c
          dsimp only at hle
          linarith
        have hai_not_act : ai ∉ activePts q C A ξ_opt := by
          intro hai_act
          have hact_ξ : ∀ a ∈ activePts q C A ξ_opt, dist ξ_opt a ≤ C ^ (1 / q) := fun a ha ↦
            (dist_rpow_le_iff hq hC.le ξ_opt a).mp (mem_activePts_iff.mp ha).2
          have hle := sub_filter_card_mul_le_cutoffObj hq hC A B ai ξ_opt ξ_opt hsubB
            (hact_ξ ai hai_act) hact_ξ
          dsimp only at hle
          linarith
        have hsubB_er : activePts q C A ξ_opt ⊆ B.erase ai := fun a ha ↦
          Finset.mem_erase.mpr ⟨fun h ↦ hai_not_act (h ▸ ha), hsubB ha⟩
        exact ih best (B.erase ai) hrest_nodup hinv
          ((List.mem_cons.mp hp₁).resolve_left hai_ne_p₁.symm)
          ((List.mem_cons.mp hp₂).resolve_left hai_ne_p₂.symm)
          hp_ne hpow hc_sph hξ_opt hsubB_er hsubC hfour
      · -- ai was not pruned: run inner loop!
        obtain ⟨h1, _, _⟩ :=
          foldl_evalPairGen_props hdim wrap objR hC hwrap solveClassic ai rest best hinv
        rcases List.mem_cons.mp hp₁ with rfl | hp₁_rest
        · have hp₂_rest : p₂ ∈ rest := (List.mem_cons.mp hp₂).resolve_left hp_ne.symm
          have hhit := foldl_evalPairGen_hits hdim wrap objR hq hC hA hwrap solveClassic hsolve
            p₁ rest best hinv hp₂_rest (Or.inl ⟨rfl, rfl⟩) hp_ne hpow hc_sph hξ_opt hfour
          obtain ⟨_, g2, _⟩ :=
            prunedDreznerLoopGen_props hdim wrap objR hC hwrap solveClassic rest _ B h1
          exact g2.trans hhit
        · rcases List.mem_cons.mp hp₂ with rfl | hp₂_rest
          · have hhit := foldl_evalPairGen_hits hdim wrap objR hq hC hA hwrap solveClassic hsolve
              p₂ rest best hinv hp₁_rest (Or.inr ⟨rfl, rfl⟩) hp_ne hpow hc_sph hξ_opt hfour
            obtain ⟨_, g2, _⟩ :=
              prunedDreznerLoopGen_props hdim wrap objR hC hwrap solveClassic rest _ B h1
            exact g2.trans hhit
          · exact ih _ B hrest_nodup h1 hp₁_rest hp₂_rest hp_ne hpow hc_sph hξ_opt hsubB hsubC
              hfour

omit [NormedSpace ℝ E] in
/-- Helper for the single-active-point case $|\mathrm{active}_C(\xi^*)| \le 1$:
$(n - 1) C \le \mathcal{Z}_C^*(\mathcal{A})$. -/
private lemma pred_card_mul_le_cutoffOptVal_of_card_activePts_le_one
    {q C : ℝ} (hC : 0 ≤ C) {A : Finset E} {ξ : E}
    (hξ : ξ ∈ cutoffOptSol q C A) (hle1 : (activePts q C A ξ).card ≤ 1) :
    ((A.card : ℝ) - 1) * C ≤ cutoffOptVal q C A := by
  have hsum := card_activePts_add_card_constPts q C A ξ
  have hconst_ge : (A.card : ℝ) - 1 ≤ (constPts q C A ξ).card := by
    have hnat : A.card ≤ 1 + (constPts q C A ξ).card := by omega
    have hreal : (A.card : ℝ) ≤ 1 + (constPts q C A ξ).card := by exact_mod_cast hnat
    linarith
  have heq := cutoffObj_eq_barycenterObj_activePts_add q C A ξ
  have hnn := barycenterObj_nonneg q (activePts q C A ξ) ξ
  have hmul : ((A.card : ℝ) - 1) * C ≤ (constPts q C A ξ).card * C :=
    mul_le_mul_of_nonneg_right hconst_ge hC
  have hval := (mem_cutoffOptSol_iff_eq_cutoffOptVal hC q A ξ).mp hξ
  linarith

/-- Loop invariant for `dreznerAlgo`: any property `P : E → Prop` satisfied by every single-point
location `a ∈ A` and every nonempty classical candidate `solveClassic T` with
`T ∈ fourCandSubsets (activePts q C A c) ai aj` (for `ai, aj ∈ A`, `ai ≠ aj`, and
`c ∈ Metric.sphere ai (C ^ (1 / q)) ∩ Metric.sphere aj (C ^ (1 / q))`) holds at
`(dreznerAlgo q C hA solveClassic).barycenter`, with `objVal = cutoffObj q C A barycenter`. -/
theorem dreznerAlgo_barycenter_mem_of_invariant [FiniteDimensional ℝ E] [StrictConvexSpace ℝ E]
    (hdim : Module.finrank ℝ E = 2) {q C : ℝ} (hC : 0 < C) {A : Finset E} (hA : A.Nonempty)
    (solveClassic : Finset E → E) (P : E → Prop)
    (hinit : ∀ a ∈ A, P a)
    (hcand : ∀ {ai aj c : E} {T : Finset E}, ai ∈ A → aj ∈ A → ai ≠ aj →
      c ∈ Metric.sphere ai (C ^ (1 / q)) ∩ Metric.sphere aj (C ^ (1 / q)) →
      T ∈ fourCandSubsets (activePts q C A c) ai aj → T.Nonempty → P (solveClassic T)) :
    let out := dreznerAlgo q C hA solveClassic
    out.objVal = cutoffObj q C A out.barycenter ∧ P out.barycenter := by
  classical
  have hcand_step : ∀ {ai aj c : E}, ai ∈ A → aj ∈ A → ai ≠ aj →
      c ∈ Metric.sphere ai (C ^ (1 / q)) ∩ Metric.sphere aj (C ^ (1 / q)) →
      ∀ (L : List (Finset E)) (best : E × ℝ × ℕ),
        (∀ T ∈ L, T ∈ fourCandSubsets (activePts q C A c) ai aj) →
        best.2.1 = cutoffObj q C A best.1 → P best.1 →
        let out := L.foldl (fun b Sk ↦ evalCandGen id q C A solveClassic Sk b) best
        out.2.1 = cutoffObj q C A out.1 ∧ P out.1 := by
    intro ai aj c hai haj hne hc L
    induction L with
    | nil => intro best _ hinv hP; exact ⟨hinv, hP⟩
    | cons T rest ih =>
      intro best hL hinv hP
      have hstep : (evalCandGen id q C A solveClassic T best).2.1 =
            cutoffObj q C A (evalCandGen id q C A solveClassic T best).1 ∧
          P (evalCandGen id q C A solveClassic T best).1 := by
        dsimp [evalCandGen]
        split_ifs with hTne hlt
        · exact ⟨rfl, hcand hai haj hne hc (hL T List.mem_cons_self) hTne⟩
        · exact ⟨hinv, hP⟩
        · exact ⟨hinv, hP⟩
      exact ih _ (fun S hS ↦ hL S (List.mem_cons_of_mem _ hS)) hstep.1 hstep.2
  have hpair_step : ∀ {ai aj : E}, ai ∈ A → aj ∈ A → ∀ (best : E × ℝ × ℕ),
      best.2.1 = cutoffObj q C A best.1 → P best.1 →
      let out := evalPairGen id q C A solveClassic ai aj best
      out.2.1 = cutoffObj q C A out.1 ∧ P out.1 := by
    intro ai aj hai haj best hinv hP
    dsimp [evalPairGen]
    split_ifs with hguard
    · have hcs : ∀ c ∈ (sphereInterFinset ai aj (C ^ (1 / q))).toList,
          c ∈ Metric.sphere ai (C ^ (1 / q)) ∩ Metric.sphere aj (C ^ (1 / q)) := fun c hc ↦
        (mem_sphereInterFinset_iff hdim hguard.1 (Real.rpow_pos_of_pos hC _) c).mp
          (Finset.mem_toList.mp hc)
      have hfold_c : ∀ (L : List E) (b : E × ℝ × ℕ),
          (∀ c ∈ L, c ∈ Metric.sphere ai (C ^ (1 / q)) ∩ Metric.sphere aj (C ^ (1 / q))) →
          b.2.1 = cutoffObj q C A b.1 → P b.1 →
          let out := L.foldl (fun b' ck ↦ evalCenterGen id q C A solveClassic ai aj ck b') b
          out.2.1 = cutoffObj q C A out.1 ∧ P out.1 := by
        intro L
        induction L with
        | nil => intro b _ hb1 hb2; exact ⟨hb1, hb2⟩
        | cons c rest ih =>
          intro b hcL hb1 hb2
          have h1 := hcand_step hai haj hguard.1 (hcL c List.mem_cons_self)
            (fourCandSubsets (activePts q C A c) ai aj) b (fun _ h ↦ h) hb1 hb2
          exact ih _ (fun c' hc' ↦ hcL c' (List.mem_cons_of_mem _ hc')) h1.1 h1.2
      exact hfold_c _ best hcs hinv hP
    · exact ⟨hinv, hP⟩
  have hloop : ∀ (pts : List E) (best : E × ℝ × ℕ), (∀ x ∈ pts, x ∈ A) →
      best.2.1 = cutoffObj q C A best.1 → P best.1 →
      let out := dreznerLoop q C A solveClassic pts best
      out.2.1 = cutoffObj q C A out.1 ∧ P out.1 := by
    intro pts
    induction pts with
    | nil => intro best _ hinv hP; exact ⟨hinv, hP⟩
    | cons ai rest ih =>
      intro best hmem hinv hP
      have hai : ai ∈ A := hmem ai List.mem_cons_self
      have hrest : ∀ x ∈ rest, x ∈ A := fun x hx ↦ hmem x (List.mem_cons_of_mem _ hx)
      have hfold : ∀ (L : List E) (b : E × ℝ × ℕ), (∀ y ∈ L, y ∈ A) →
          b.2.1 = cutoffObj q C A b.1 → P b.1 →
          let out := L.foldl (fun b' aj ↦ evalPairGen id q C A solveClassic ai aj b') b
          out.2.1 = cutoffObj q C A out.1 ∧ P out.1 := by
        intro L
        induction L with
        | nil => intro b _ hb1 hb2; exact ⟨hb1, hb2⟩
        | cons aj tail ihL =>
          intro b hL hb1 hb2
          have h1 := hpair_step hai (hL aj List.mem_cons_self) b hb1 hb2
          exact ihL _ (fun y hy ↦ hL y (List.mem_cons_of_mem _ hy)) h1.1 h1.2
      have h1 := hfold rest best hrest hinv hP
      exact ih _ hrest h1.1 h1.2
  exact hloop A.toList (hA.choose, cutoffObj q C A hA.choose, 0)
    (fun x hx ↦ Finset.mem_toList.mp hx) rfl (hinit hA.choose hA.choose_spec)

/-- Theorem 6 (`MSS_Location_problems.tex:L443`, Drezner's planar reduction): in any 2D strictly
convex real normed space, for $q > 0$, $C > 0$, and nonempty $\mathcal{A}$ in general
$C^{1/q}$-sphere position, Algorithm 1 (`dreznerAlgo`, `MSS_Location_problems.tex:L396-409`)
computes an optimal cutoff barycenter $\xi^* \in \mathcal{X}_C^*(\mathcal{A})$ and
$\mathcal{Z}_C^*(\mathcal{A})$ using at most $4 n (n - 1) = \mathcal{O}(n^2)$ classical solver
calls. -/
theorem dreznerAlgo_correct_and_solverCalls_le [FiniteDimensional ℝ E] [StrictConvexSpace ℝ E]
    (hdim : Module.finrank ℝ E = 2) {q C : ℝ} (hq : 0 < q) (hC : 0 < C)
    {A : Finset E} (hA : A.Nonempty) (hgp : InGeneralSpherePosition (C ^ (1 / q)) A)
    (solveClassic : Finset E → E)
    (hsolve : ∀ B : Finset E, B.Nonempty → B ⊆ A → solveClassic B ∈ optSol q B) :
    let out := dreznerAlgo q C hA solveClassic
    out.barycenter ∈ cutoffOptSol q C A ∧
      out.objVal = cutoffOptVal q C A ∧
      out.solverCalls ≤ 4 * A.card * (A.card - 1) := by
  classical
  have _ : Nonempty E := ⟨hA.choose⟩
  set a₁ := hA.choose
  have ha₁A : a₁ ∈ A := hA.choose_spec
  obtain ⟨hinv_out, hmono_out, hcalls_out⟩ :=
    dreznerLoop_props hdim hC A solveClassic A.toList (a₁, cutoffObj q C A a₁, 0) rfl
  rw [Finset.length_toList] at hcalls_out
  obtain ⟨ξ_opt, hξ_opt⟩ := cutoffOptSol_nonempty hq hC A
  have hout_le : (dreznerAlgo q C hA solveClassic).objVal ≤ cutoffOptVal q C A := by
    by_cases hcard2 : 2 ≤ (activePts q C A ξ_opt).card
    · obtain ⟨p₁, hp₁A, p₂, hp₂A, c, hne, hpow, hcsph, _, hfour⟩ :=
        exists_two_sphere_center_activePts_mem_four hdim hq hC hgp ξ_opt hcard2
      exact dreznerLoop_hits hdim hq hC hA solveClassic hsolve A.toList
        (a₁, cutoffObj q C A a₁, 0) A.nodup_toList rfl
        (Finset.mem_toList.mpr hp₁A) (Finset.mem_toList.mpr hp₂A) hne hpow hcsph hξ_opt hfour
    · have hle1 : (activePts q C A ξ_opt).card ≤ 1 := by omega
      have hlb := pred_card_mul_le_cutoffOptVal_of_card_activePts_le_one hC.le hξ_opt hle1
      have hub := cutoffObj_mem_le_pred_card_mul hq hC.le ha₁A
      exact hmono_out.trans (hub.trans hlb)
  have hout_ge : cutoffOptVal q C A ≤ (dreznerAlgo q C hA solveClassic).objVal := by
    dsimp [dreznerAlgo]
    rw [hinv_out]
    exact cutoffOptVal_le_cutoffObj hC.le q A _
  have hval_eq : (dreznerAlgo q C hA solveClassic).objVal = cutoffOptVal q C A :=
    le_antisymm hout_le hout_ge
  have hopt_sol : (dreznerAlgo q C hA solveClassic).barycenter ∈ cutoffOptSol q C A := by
    rw [mem_cutoffOptSol_iff_eq_cutoffOptVal hC.le q A]
    exact hinv_out.symm.trans hval_eq
  exact ⟨hopt_sol, hval_eq, by simpa [dreznerAlgo] using hcalls_out⟩

/-- Theorem 9 (`MSS_Location_problems.tex:L528`): in any 2D strictly convex real normed space, for
$q > 0$, $C > 0$, and nonempty $\mathcal{A}$ in general $C^{1/q}$-sphere position, Algorithm 2
(`improvedDreznerAlgo`, `MSS_Location_problems.tex:L506-520`) computes an optimal cutoff
barycenter $\xi^* \in \mathcal{X}_C^*(\mathcal{A})$ and $\mathcal{Z}_C^*(\mathcal{A})$ using
at most $4 n (n - 1) = \mathcal{O}(n^2)$ classical solver calls. -/
theorem improvedDreznerAlgo_correct_and_solverCalls_le
    [FiniteDimensional ℝ E] [StrictConvexSpace ℝ E]
    (hdim : Module.finrank ℝ E = 2) {q C : ℝ} (hq : 0 < q) (hC : 0 < C)
    {A : Finset E} (hA : A.Nonempty) (hgp : InGeneralSpherePosition (C ^ (1 / q)) A)
    (solveClassic : Finset E → E)
    (hsolve : ∀ B : Finset E, B.Nonempty → B ⊆ A → solveClassic B ∈ optSol q B) :
    let out := improvedDreznerAlgo q C hA solveClassic
    out.barycenter ∈ cutoffOptSol q C A ∧
      out.objVal = cutoffOptVal q C A ∧
      out.solverCalls ≤ 4 * A.card * (A.card - 1) := by
  classical
  have _ : Nonempty E := ⟨hA.choose⟩
  set a₁ := hA.choose
  have ha₁A : a₁ ∈ A := hA.choose_spec
  obtain ⟨hinv_out, hmono_out, hcalls_out⟩ :=
    prunedDreznerLoopGen_props hdim id (cutoffObj q C A) hC (fun _ ↦ rfl) solveClassic A.toList
      (a₁, cutoffObj q C A a₁, 0) A rfl
  rw [Finset.length_toList] at hcalls_out
  obtain ⟨ξ_opt, hξ_opt⟩ := cutoffOptSol_nonempty hq hC A
  have hout_le : (improvedDreznerAlgo q C hA solveClassic).objVal ≤ cutoffOptVal q C A := by
    by_cases hcard2 : 2 ≤ (activePts q C A ξ_opt).card
    · obtain ⟨p₁, hp₁A, p₂, hp₂A, c, hne, hpow, hcsph, hsubC, hfour⟩ :=
        exists_two_sphere_center_activePts_mem_four hdim hq hC hgp ξ_opt hcard2
      exact prunedDreznerLoopGen_hits hdim id (cutoffObj q C A) hq hC hA (fun _ ↦ rfl)
        solveClassic hsolve A.toList (a₁, cutoffObj q C A a₁, 0) A A.nodup_toList rfl
        (Finset.mem_toList.mpr hp₁A) (Finset.mem_toList.mpr hp₂A) hne hpow hcsph hξ_opt
        (activePts_subset q C A ξ_opt) hsubC hfour
    · have hle1 : (activePts q C A ξ_opt).card ≤ 1 := by omega
      have hlb := pred_card_mul_le_cutoffOptVal_of_card_activePts_le_one hC.le hξ_opt hle1
      have hub := cutoffObj_mem_le_pred_card_mul hq hC.le ha₁A
      exact hmono_out.trans (hub.trans hlb)
  have hout_ge : cutoffOptVal q C A ≤ (improvedDreznerAlgo q C hA solveClassic).objVal := by
    dsimp [improvedDreznerAlgo]
    rw [hinv_out]
    exact cutoffOptVal_le_cutoffObj hC.le q A _
  have hval_eq : (improvedDreznerAlgo q C hA solveClassic).objVal = cutoffOptVal q C A :=
    le_antisymm hout_le hout_ge
  have hopt_sol : (improvedDreznerAlgo q C hA solveClassic).barycenter ∈ cutoffOptSol q C A := by
    rw [mem_cutoffOptSol_iff_eq_cutoffOptVal hC.le q A]
    exact hinv_out.symm.trans hval_eq
  exact ⟨hopt_sol, hval_eq, by simpa [improvedDreznerAlgo] using hcalls_out⟩

/-- Theorem 20 (`MSS_Location_problems.tex:L954`, repaired for
$(\mathrm{Bar}_{C,\alpha}(\mathcal{A}))$ across all $\alpha \ge 0$): in any 2D strictly convex real
normed space, for $q > 0$, $C > 0$, $\alpha \ge 0$, and nonempty $\mathcal{A}$ in general
$C^{1/q}$-sphere position, Algorithm 3 (`emptyImprovedDreznerAlgo`,
`MSS_Location_problems.tex:L934-946`) computes an optimal extended barycenter
$\xi^* \in \mathcal{X}_{C,\alpha}^*(\mathcal{A})$ and $\mathcal{Z}_{C,\alpha}^*(\mathcal{A})$
using at most $4 n (n - 1) = \mathcal{O}(n^2)$ classical solver calls. -/
theorem emptyImprovedDreznerAlgo_correct_and_solverCalls_le
    [FiniteDimensional ℝ E] [StrictConvexSpace ℝ E]
    (hdim : Module.finrank ℝ E = 2) {q C α : ℝ} (hq : 0 < q) (hC : 0 < C) (hα : 0 ≤ α)
    {A : Finset E} (hA : A.Nonempty) (hgp : InGeneralSpherePosition (C ^ (1 / q)) A)
    (solveClassic : Finset E → E)
    (hsolve : ∀ B : Finset E, B.Nonempty → B ⊆ A → solveClassic B ∈ optSol q B) :
    let out := emptyImprovedDreznerAlgo q C α hA solveClassic
    out.barycenter ∈ emptyOptSol q C α A ∧
      out.objVal = emptyOptVal q C α A ∧
      out.solverCalls ≤ 4 * A.card * (A.card - 1) := by
  classical
  have _ : Nonempty E := ⟨hA.choose⟩
  set a₁ := hA.choose
  have ha₁A : a₁ ∈ A := hA.choose_spec
  set zNone := (A.card : ℝ) * (α * C)
  set zOne := cutoffObj q C A a₁
  set init : Option E × ℝ × ℕ := if zOne < zNone then (some a₁, zOne, 0) else (none, zNone, 0)
  have hinit_inv : init.2.1 = emptyObj q C α A init.1 := by
    dsimp [init]
    split_ifs <;> simp [zOne, zNone]
  have hinit_le_none : init.2.1 ≤ zNone := by
    dsimp [init]; split_ifs with hlt; · exact hlt.le
    · exact le_rfl
  have hinit_le_one : init.2.1 ≤ zOne := by
    dsimp [init]; split_ifs with hlt; · exact le_rfl
    · exact le_of_not_gt hlt
  obtain ⟨hinv_out, hmono_out, hcalls_out⟩ :=
    prunedDreznerLoopGen_props hdim some (emptyObj q C α A) hC (emptyObj_some q C α A)
      solveClassic A.toList init A hinit_inv
  rw [Finset.length_toList] at hcalls_out
  obtain ⟨ξ_opt, hξ_opt⟩ := cutoffOptSol_nonempty hq hC A
  have hout_le_cut :
      (emptyImprovedDreznerAlgo q C α hA solveClassic).objVal ≤ cutoffOptVal q C A := by
    by_cases hcard2 : 2 ≤ (activePts q C A ξ_opt).card
    · obtain ⟨p₁, hp₁A, p₂, hp₂A, c, hne, hpow, hcsph, hsubC, hfour⟩ :=
        exists_two_sphere_center_activePts_mem_four hdim hq hC hgp ξ_opt hcard2
      exact prunedDreznerLoopGen_hits hdim some (emptyObj q C α A) hq hC hA
        (emptyObj_some q C α A) solveClassic hsolve A.toList init A A.nodup_toList hinit_inv
        (Finset.mem_toList.mpr hp₁A) (Finset.mem_toList.mpr hp₂A) hne hpow hcsph hξ_opt
        (activePts_subset q C A ξ_opt) hsubC hfour
    · have hle1 : (activePts q C A ξ_opt).card ≤ 1 := by omega
      have hlb := pred_card_mul_le_cutoffOptVal_of_card_activePts_le_one hC.le hξ_opt hle1
      have hub := cutoffObj_mem_le_pred_card_mul hq hC.le ha₁A
      exact hmono_out.trans (hinit_le_one.trans (hub.trans hlb))
  have hout_le_none : (emptyImprovedDreznerAlgo q C α hA solveClassic).objVal ≤
      emptyObj q C α A none := by
    rw [emptyObj_none]
    exact hmono_out.trans hinit_le_none
  have hopt_sol : (emptyImprovedDreznerAlgo q C α hA solveClassic).barycenter ∈
      emptyOptSol q C α A := by
    rw [mem_emptyOptSol_iff]
    intro y
    have hval_b : emptyObj q C α A (emptyImprovedDreznerAlgo q C α hA solveClassic).barycenter =
        (emptyImprovedDreznerAlgo q C α hA solveClassic).objVal := hinv_out.symm
    rw [hval_b]
    cases y with
    | none => exact hout_le_none
    | some x =>
      rw [emptyObj_some]
      exact hout_le_cut.trans (cutoffOptVal_le_cutoffObj hC.le q A x)
  have hval_eq : (emptyImprovedDreznerAlgo q C α hA solveClassic).objVal =
      emptyOptVal q C α A := by
    have hval_b : (emptyImprovedDreznerAlgo q C α hA solveClassic).objVal =
        emptyObj q C α A (emptyImprovedDreznerAlgo q C α hA solveClassic).barycenter := hinv_out
    rw [hval_b]
    exact (mem_emptyOptSol_iff_eq_emptyOptVal hC.le hα q A _).mp hopt_sol
  have hinit_calls : init.2.2 = 0 := by dsimp [init]; split_ifs <;> rfl
  rw [hinit_calls, zero_add] at hcalls_out
  exact ⟨hopt_sol, hval_eq, hcalls_out⟩

/-- Verbatim-initialization Theorem 20 (`MSS_Location_problems.tex:L939,954`,
`emptyImprovedDreznerAlgoRaw`): when $0 \le \alpha \le \frac{n - 1}{n}$ (the non-redundant
empty-option regime), initializing Algorithm 3 solely with $\xi^* \leftarrow \emptyset$ and
$\mathcal{Z}_{C,\alpha}^* \leftarrow n \alpha C$ also solves
$(\mathrm{Bar}_{C,\alpha}(\mathcal{A}))$ in at most $4 n (n - 1)$ classical solver calls. -/
theorem emptyImprovedDreznerAlgoRaw_correct_and_solverCalls_le
    [FiniteDimensional ℝ E] [StrictConvexSpace ℝ E]
    (hdim : Module.finrank ℝ E = 2) {q C α : ℝ} (hq : 0 < q) (hC : 0 < C) (hα : 0 ≤ α)
    {A : Finset E} (hA : A.Nonempty) (hα_le : α ≤ ((A.card : ℝ) - 1) / A.card)
    (hgp : InGeneralSpherePosition (C ^ (1 / q)) A)
    (solveClassic : Finset E → E)
    (hsolve : ∀ B : Finset E, B.Nonempty → B ⊆ A → solveClassic B ∈ optSol q B) :
    let out := emptyImprovedDreznerAlgoRaw q C α A solveClassic
    out.barycenter ∈ emptyOptSol q C α A ∧
      out.objVal = emptyOptVal q C α A ∧
      out.solverCalls ≤ 4 * A.card * (A.card - 1) := by
  classical
  have _ : Nonempty E := ⟨hA.choose⟩
  set z0 := (A.card : ℝ) * (α * C)
  have hinit_inv : ((none : Option E), z0, (0 : ℕ)).2.1 =
      emptyObj q C α A (none : Option E) := by simp [z0]
  obtain ⟨hinv_out, hmono_out, hcalls_out⟩ :=
    prunedDreznerLoopGen_props hdim some (emptyObj q C α A) hC (emptyObj_some q C α A)
      solveClassic A.toList ((none : Option E), z0, 0) A hinit_inv
  rw [Finset.length_toList, zero_add] at hcalls_out
  obtain ⟨ξ_opt, hξ_opt⟩ := cutoffOptSol_nonempty hq hC A
  have hn_pos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hz0_le_pred : z0 ≤ ((A.card : ℝ) - 1) * C := by
    have hmul : (A.card : ℝ) * α ≤ (A.card : ℝ) - 1 := by
      have := (le_div_iff₀ hn_pos).mp hα_le
      linarith
    calc z0 = ((A.card : ℝ) * α) * C := by dsimp [z0]; ring
      _ ≤ ((A.card : ℝ) - 1) * C := mul_le_mul_of_nonneg_right hmul hC.le
  have hout_le_cut : (emptyImprovedDreznerAlgoRaw q C α A solveClassic).objVal ≤
      cutoffOptVal q C A := by
    by_cases hcard2 : 2 ≤ (activePts q C A ξ_opt).card
    · obtain ⟨p₁, hp₁A, p₂, hp₂A, c, hne, hpow, hcsph, hsubC, hfour⟩ :=
        exists_two_sphere_center_activePts_mem_four hdim hq hC hgp ξ_opt hcard2
      exact prunedDreznerLoopGen_hits hdim some (emptyObj q C α A) hq hC hA
        (emptyObj_some q C α A) solveClassic hsolve A.toList ((none : Option E), z0, 0) A
        A.nodup_toList hinit_inv (Finset.mem_toList.mpr hp₁A) (Finset.mem_toList.mpr hp₂A) hne
        hpow hcsph hξ_opt (activePts_subset q C A ξ_opt) hsubC hfour
    · have hle1 : (activePts q C A ξ_opt).card ≤ 1 := by omega
      have hlb := pred_card_mul_le_cutoffOptVal_of_card_activePts_le_one hC.le hξ_opt hle1
      exact hmono_out.trans (hz0_le_pred.trans hlb)
  have hout_le_none : (emptyImprovedDreznerAlgoRaw q C α A solveClassic).objVal ≤
      emptyObj q C α A none := by
    rw [emptyObj_none]
    exact hmono_out
  have hopt_sol : (emptyImprovedDreznerAlgoRaw q C α A solveClassic).barycenter ∈
      emptyOptSol q C α A := by
    rw [mem_emptyOptSol_iff]
    intro y
    have hval_b : emptyObj q C α A (emptyImprovedDreznerAlgoRaw q C α A solveClassic).barycenter =
        (emptyImprovedDreznerAlgoRaw q C α A solveClassic).objVal := hinv_out.symm
    rw [hval_b]
    cases y with
    | none => exact hout_le_none
    | some x =>
      rw [emptyObj_some]
      exact hout_le_cut.trans (cutoffOptVal_le_cutoffObj hC.le q A x)
  have hval_eq : (emptyImprovedDreznerAlgoRaw q C α A solveClassic).objVal =
      emptyOptVal q C α A := by
    have hval_b : (emptyImprovedDreznerAlgoRaw q C α A solveClassic).objVal =
        emptyObj q C α A (emptyImprovedDreznerAlgoRaw q C α A solveClassic).barycenter := hinv_out
    rw [hval_b]
    exact (mem_emptyOptSol_iff_eq_emptyOptVal hC.le hα q A _).mp hopt_sol
  exact ⟨hopt_sol, hval_eq, hcalls_out⟩

omit [NormedSpace ℝ E] in
private lemma foldl_evalPairGen_eq_of_no_pair {R : Type*} (wrap : E → R) {q C : ℝ}
    {A : Finset E} (solveClassic : Finset E → E)
    (hno : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ (dist x y ^ q ≤ 2 ^ q * C)) {ai : E} (hai : ai ∈ A) :
    ∀ (rest : List E) (best : R × ℝ × ℕ), (∀ y ∈ rest, y ∈ A) →
      rest.foldl (fun b aj ↦ evalPairGen wrap q C A solveClassic ai aj b) best = best := by
  intro rest
  induction rest with
  | nil => intro best _; rfl
  | cons aj tail ih =>
    intro best hmem
    have haj : aj ∈ A := hmem aj List.mem_cons_self
    have hstep : evalPairGen wrap q C A solveClassic ai aj best = best := by
      unfold evalPairGen
      split_ifs with h
      · exact absurd h.2 (hno ai hai aj haj h.1)
      · rfl
    simp only [List.foldl_cons, hstep]
    exact ih best (fun y hy ↦ hmem y (List.mem_cons_of_mem _ hy))

omit [NormedSpace ℝ E] in
private lemma prunedDreznerLoopGen_eq_of_no_pair {R : Type*} (wrap : E → R) {q C : ℝ}
    {A : Finset E} (solveClassic : Finset E → E)
    (hno : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ (dist x y ^ q ≤ 2 ^ q * C)) :
    ∀ (pts : List E) (best : R × ℝ × ℕ) (B : Finset E), (∀ x ∈ pts, x ∈ A) →
      prunedDreznerLoopGen wrap q C A solveClassic pts best B = best := by
  classical
  intro pts
  induction pts with
  | nil => intro best _ _; rfl
  | cons ai rest ih =>
    intro best B hmem
    have hai : ai ∈ A := hmem ai List.mem_cons_self
    have hrest : ∀ x ∈ rest, x ∈ A := fun x hx ↦ hmem x (List.mem_cons_of_mem _ hx)
    dsimp [prunedDreznerLoopGen]
    split_ifs with hprune
    · exact ih best (B.erase ai) hrest
    · rw [foldl_evalPairGen_eq_of_no_pair wrap solveClassic hno hai rest best hrest]
      exact ih best B hrest

omit [NormedSpace ℝ E] in
/-- When no distinct pair in $\mathcal{A}$ satisfies $d(x, y)^q \le 2^q C$,
`emptyImprovedDreznerAlgoRaw` performs zero inner-loop updates and returns its initial empty
solution `(none, |A| * (α * C), 0)`. -/
lemma emptyImprovedDreznerAlgoRaw_eq_of_no_pair {q C α : ℝ} {A : Finset E}
    (solveClassic : Finset E → E)
    (hno : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ (dist x y ^ q ≤ 2 ^ q * C)) :
    emptyImprovedDreznerAlgoRaw q C α A solveClassic =
      { barycenter := none, objVal := (A.card : ℝ) * (α * C), solverCalls := 0 } := by
  classical
  have hloop :=
    prunedDreznerLoopGen_eq_of_no_pair some solveClassic hno A.toList
      ((none : Option E), (A.card : ℝ) * (α * C), 0) A (fun x hx ↦ Finset.mem_toList.mp hx)
  dsimp [emptyImprovedDreznerAlgoRaw]
  rw [hloop]

omit [NormedSpace ℝ E] in
private lemma foldl_evalPairRaw_eq_of_no_pair {q C : ℝ} {A : Finset E}
    (solveClassic : Finset E → E)
    (hno : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ (dist x y ^ q ≤ 2 ^ q * C)) {ai : E} (hai : ai ∈ A) :
    ∀ (rest : List E) (best : E × WithTop ℝ × ℕ), (∀ y ∈ rest, y ∈ A) →
      rest.foldl (fun b aj ↦ evalPairRaw q C A solveClassic ai aj b) best = best := by
  intro rest
  induction rest with
  | nil => intro best _; rfl
  | cons aj tail ih =>
    intro best hmem
    have haj : aj ∈ A := hmem aj List.mem_cons_self
    have hstep : evalPairRaw q C A solveClassic ai aj best = best := by
      unfold evalPairRaw
      split_ifs with h
      · exact absurd h.2 (hno ai hai aj haj h.1)
      · rfl
    simp only [List.foldl_cons, hstep]
    exact ih best (fun y hy ↦ hmem y (List.mem_cons_of_mem _ hy))

omit [NormedSpace ℝ E] in
private lemma dreznerLoopRaw_eq_of_no_pair {q C : ℝ} {A : Finset E}
    (solveClassic : Finset E → E)
    (hno : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ (dist x y ^ q ≤ 2 ^ q * C)) :
    ∀ (pts : List E) (best : E × WithTop ℝ × ℕ), (∀ x ∈ pts, x ∈ A) →
      dreznerLoopRaw q C A solveClassic pts best = best := by
  intro pts
  induction pts with
  | nil => intro best _; rfl
  | cons ai rest ih =>
    intro best hmem
    have hai : ai ∈ A := hmem ai List.mem_cons_self
    have hrest : ∀ x ∈ rest, x ∈ A := fun x hx ↦ hmem x (List.mem_cons_of_mem _ hx)
    dsimp [dreznerLoopRaw]
    rw [foldl_evalPairRaw_eq_of_no_pair solveClassic hno hai rest best hrest]
    exact ih best hrest

omit [NormedSpace ℝ E] in
/-- When no distinct pair in $\mathcal{A}$ satisfies $d(x, y)^q \le 2^q C$, verbatim
$\infty$-initialized Algorithm 1 (`dreznerAlgoRaw`) performs zero inner-loop updates and returns
its initial objective value `⊤` ($\infty$). -/
lemma dreznerAlgoRaw_eq_of_no_pair {q C : ℝ} {A : Finset E} (hA : A.Nonempty)
    (solveClassic : Finset E → E)
    (hno : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ (dist x y ^ q ≤ 2 ^ q * C)) :
    dreznerAlgoRaw q C hA solveClassic =
      { barycenter := hA.choose, objVal := ⊤, solverCalls := 0 } := by
  classical
  have hloop :=
    dreznerLoopRaw_eq_of_no_pair solveClassic hno A.toList (hA.choose, ⊤, 0)
      (fun x hx ↦ Finset.mem_toList.mp hx)
  dsimp [dreznerAlgoRaw]
  rw [hloop]

end DreznerProofs

section DreznerRawProofs

variable {E : Type*} [NormedAddCommGroup E]

private lemma evalCandRaw_props {q C : ℝ} {A : Finset E} (solveClassic : Finset E → E)
    (Sk : Finset E) (best : E × WithTop ℝ × ℕ)
    (hinv : best.2.1 ≠ ⊤ → best.2.1 = (cutoffObj q C A best.1 : WithTop ℝ)) :
    let out := evalCandRaw q C A solveClassic Sk best
    (out.2.1 ≠ ⊤ → out.2.1 = (cutoffObj q C A out.1 : WithTop ℝ)) ∧
      out.2.1 ≤ best.2.1 ∧ out.2.2 ≤ best.2.2 + 1 := by
  dsimp [evalCandRaw]
  split_ifs with hne hlt
  · exact ⟨fun _ ↦ rfl, hlt.le, le_rfl⟩
  · exact ⟨hinv, le_rfl, le_rfl⟩
  · exact ⟨hinv, le_rfl, Nat.le_succ _⟩

private lemma evalCandRaw_hits {q C : ℝ} (hC : 0 ≤ C) {A : Finset E} (solveClassic : Finset E → E)
    (hsolve : ∀ B : Finset E, B.Nonempty → B ⊆ A → solveClassic B ∈ optSol q B)
    (Sk : Finset E) (best : E × WithTop ℝ × ℕ) (hSk_ne : Sk.Nonempty) (hSk_sub : Sk ⊆ A)
    {ξ_opt : E} (hξ_opt : ξ_opt ∈ cutoffOptSol q C A) (hact : activePts q C A ξ_opt = Sk) :
    (evalCandRaw q C A solveClassic Sk best).2.1 ≤ (cutoffOptVal q C A : WithTop ℝ) := by
  have hsol_Sk : solveClassic Sk ∈ optSol q Sk := hsolve Sk hSk_ne hSk_sub
  have hsol_cut : solveClassic Sk ∈ cutoffOptSol q C A :=
    optSol_activePts_subset_cutoffOptSol hξ_opt (hact.symm ▸ hsol_Sk)
  have hval : cutoffObj q C A (solveClassic Sk) = cutoffOptVal q C A :=
    (mem_cutoffOptSol_iff_eq_cutoffOptVal hC q A _).mp hsol_cut
  dsimp [evalCandRaw]
  simp only [hSk_ne, ↓reduceIte]
  split_ifs with hlt
  · exact le_of_eq (congrArg (fun r : ℝ ↦ (r : WithTop ℝ)) hval)
  · have hle := le_of_not_gt hlt
    exact hle.trans (le_of_eq (congrArg (fun r : ℝ ↦ (r : WithTop ℝ)) hval))

private lemma foldl_evalCandRaw_props {q C : ℝ} {A : Finset E} (solveClassic : Finset E → E) :
    ∀ (L : List (Finset E)) (best : E × WithTop ℝ × ℕ),
      (best.2.1 ≠ ⊤ → best.2.1 = (cutoffObj q C A best.1 : WithTop ℝ)) →
      let out := L.foldl (fun b Sk ↦ evalCandRaw q C A solveClassic Sk b) best
      (out.2.1 ≠ ⊤ → out.2.1 = (cutoffObj q C A out.1 : WithTop ℝ)) ∧
        out.2.1 ≤ best.2.1 ∧ out.2.2 ≤ best.2.2 + L.length := by
  intro L
  induction L with
  | nil => intro best hinv; exact ⟨hinv, le_rfl, by simp⟩
  | cons Sk rest ih =>
    intro best hinv
    obtain ⟨h1, h2, h3⟩ := evalCandRaw_props solveClassic Sk best hinv
    obtain ⟨g1, g2, g3⟩ := ih _ h1
    exact ⟨g1, g2.trans h2, by simp only [List.foldl_cons, List.length_cons]; omega⟩

private lemma foldl_evalCandRaw_hits {q C : ℝ} (hC : 0 ≤ C) {A : Finset E}
    (solveClassic : Finset E → E)
    (hsolve : ∀ B : Finset E, B.Nonempty → B ⊆ A → solveClassic B ∈ optSol q B) :
    ∀ (L : List (Finset E)) (best : E × WithTop ℝ × ℕ),
      (best.2.1 ≠ ⊤ → best.2.1 = (cutoffObj q C A best.1 : WithTop ℝ)) →
      ∀ {Sk : Finset E}, Sk ∈ L → Sk.Nonempty → Sk ⊆ A →
      ∀ {ξ_opt : E}, ξ_opt ∈ cutoffOptSol q C A → activePts q C A ξ_opt = Sk →
        (L.foldl (fun b S ↦ evalCandRaw q C A solveClassic S b) best).2.1 ≤
          (cutoffOptVal q C A : WithTop ℝ) := by
  intro L
  induction L with
  | nil => intro _ _ _ hmem; simp at hmem
  | cons S0 rest ih =>
    intro best hinv Sk hmem hSk_ne hSk_sub ξ_opt hξ_opt hact
    obtain ⟨h1, _, _⟩ := evalCandRaw_props solveClassic S0 best hinv
    rcases List.mem_cons.mp hmem with rfl | hmem_rest
    · have hhit := evalCandRaw_hits hC solveClassic hsolve Sk best hSk_ne hSk_sub hξ_opt hact
      obtain ⟨_, g2, _⟩ := foldl_evalCandRaw_props solveClassic rest _ h1
      exact g2.trans hhit
    · exact ih _ h1 hmem_rest hSk_ne hSk_sub hξ_opt hact

private lemma evalCenterRaw_props {q C : ℝ} {A : Finset E} (solveClassic : Finset E → E)
    (ai aj ck : E) (best : E × WithTop ℝ × ℕ)
    (hinv : best.2.1 ≠ ⊤ → best.2.1 = (cutoffObj q C A best.1 : WithTop ℝ)) :
    let out := evalCenterRaw q C A solveClassic ai aj ck best
    (out.2.1 ≠ ⊤ → out.2.1 = (cutoffObj q C A out.1 : WithTop ℝ)) ∧
      out.2.1 ≤ best.2.1 ∧ out.2.2 ≤ best.2.2 + 4 := by
  simpa [evalCenterRaw, length_fourCandSubsets] using foldl_evalCandRaw_props solveClassic
    (fourCandSubsets (activePts q C A ck) ai aj) best hinv

private lemma foldl_evalCenterRaw_props {q C : ℝ} {A : Finset E} (solveClassic : Finset E → E)
    (ai aj : E) :
    ∀ (cs : List E) (best : E × WithTop ℝ × ℕ),
      (best.2.1 ≠ ⊤ → best.2.1 = (cutoffObj q C A best.1 : WithTop ℝ)) →
      let out := cs.foldl (fun b ck ↦ evalCenterRaw q C A solveClassic ai aj ck b) best
      (out.2.1 ≠ ⊤ → out.2.1 = (cutoffObj q C A out.1 : WithTop ℝ)) ∧
        out.2.1 ≤ best.2.1 ∧ out.2.2 ≤ best.2.2 + 4 * cs.length := by
  intro cs
  induction cs with
  | nil => intro best hinv; exact ⟨hinv, le_rfl, by simp⟩
  | cons ck rest ih =>
    intro best hinv
    obtain ⟨h1, h2, h3⟩ := evalCenterRaw_props solveClassic ai aj ck best hinv
    obtain ⟨g1, g2, g3⟩ := ih _ h1
    exact ⟨g1, g2.trans h2, by simp only [List.foldl_cons, List.length_cons]; omega⟩

private lemma foldl_evalCenterRaw_hits {q C : ℝ} (hq : 0 < q) (hC : 0 < C) {A : Finset E}
    (hA : A.Nonempty) (solveClassic : Finset E → E)
    (hsolve : ∀ B : Finset E, B.Nonempty → B ⊆ A → solveClassic B ∈ optSol q B) (ai aj : E) :
    ∀ (cs : List E) (best : E × WithTop ℝ × ℕ),
      (best.2.1 ≠ ⊤ → best.2.1 = (cutoffObj q C A best.1 : WithTop ℝ)) →
      ∀ {c ξ_opt : E}, c ∈ cs → ξ_opt ∈ cutoffOptSol q C A →
      activePts q C A ξ_opt ∈ fourCandSubsets (activePts q C A c) ai aj →
        (cs.foldl (fun b ck ↦ evalCenterRaw q C A solveClassic ai aj ck b) best).2.1 ≤
          (cutoffOptVal q C A : WithTop ℝ) := by
  intro cs
  induction cs with
  | nil => intro _ _ _ _ hc; simp at hc
  | cons c0 rest ih =>
    intro best hinv c ξ_opt hc_mem hξ_opt hfour
    obtain ⟨h1, _, _⟩ := evalCenterRaw_props solveClassic ai aj c0 best hinv
    rcases List.mem_cons.mp hc_mem with rfl | hc_rest
    · set Sk := activePts q C A ξ_opt
      have hSk_ne : Sk.Nonempty := activePts_nonempty_of_mem_cutoffOptSol hq hC hA hξ_opt
      have hSk_sub : Sk ⊆ A := activePts_subset q C A ξ_opt
      have hhit :
          (evalCenterRaw q C A solveClassic ai aj c best).2.1 ≤
            (cutoffOptVal q C A : WithTop ℝ) := by
        simpa [evalCenterRaw] using
          foldl_evalCandRaw_hits hC.le solveClassic hsolve
            (fourCandSubsets (activePts q C A c) ai aj) best hinv hfour hSk_ne hSk_sub hξ_opt rfl
      obtain ⟨_, g2, _⟩ := foldl_evalCenterRaw_props solveClassic ai aj rest _ h1
      exact g2.trans hhit
    · exact ih _ h1 hc_rest hξ_opt hfour

variable [NormedSpace ℝ E]

private lemma evalPairRaw_props [FiniteDimensional ℝ E] [StrictConvexSpace ℝ E]
    (hdim : Module.finrank ℝ E = 2) {q C : ℝ} (hC : 0 < C) {A : Finset E}
    (solveClassic : Finset E → E) (ai aj : E) (best : E × WithTop ℝ × ℕ)
    (hinv : best.2.1 ≠ ⊤ → best.2.1 = (cutoffObj q C A best.1 : WithTop ℝ)) :
    let out := evalPairRaw q C A solveClassic ai aj best
    (out.2.1 ≠ ⊤ → out.2.1 = (cutoffObj q C A out.1 : WithTop ℝ)) ∧
      out.2.1 ≤ best.2.1 ∧ out.2.2 ≤ best.2.2 + 8 := by
  classical
  dsimp [evalPairRaw]
  split_ifs with hguard
  · have hr_pos : 0 < C ^ (1 / q) := Real.rpow_pos_of_pos hC (1 / q)
    have hlen : (sphereInterFinset ai aj (C ^ (1 / q))).toList.length ≤ 2 := by
      rw [Finset.length_toList]
      exact card_sphereInterFinset_le_two hdim hguard.1 hr_pos
    obtain ⟨g1, g2, g3⟩ := foldl_evalCenterRaw_props solveClassic ai aj _ best hinv
    exact ⟨g1, g2, by omega⟩
  · exact ⟨hinv, le_rfl, by omega⟩

private lemma foldl_evalPairRaw_props [FiniteDimensional ℝ E] [StrictConvexSpace ℝ E]
    (hdim : Module.finrank ℝ E = 2) {q C : ℝ} (hC : 0 < C) {A : Finset E}
    (solveClassic : Finset E → E) (ai : E) :
    ∀ (rest : List E) (best : E × WithTop ℝ × ℕ),
      (best.2.1 ≠ ⊤ → best.2.1 = (cutoffObj q C A best.1 : WithTop ℝ)) →
      let out := rest.foldl (fun b aj ↦ evalPairRaw q C A solveClassic ai aj b) best
      (out.2.1 ≠ ⊤ → out.2.1 = (cutoffObj q C A out.1 : WithTop ℝ)) ∧
        out.2.1 ≤ best.2.1 ∧ out.2.2 ≤ best.2.2 + 8 * rest.length := by
  intro rest
  induction rest with
  | nil => intro best hinv; exact ⟨hinv, le_rfl, by simp⟩
  | cons aj tail ih =>
    intro best hinv
    obtain ⟨h1, h2, h3⟩ := evalPairRaw_props hdim hC solveClassic ai aj best hinv
    obtain ⟨g1, g2, g3⟩ := ih _ h1
    exact ⟨g1, g2.trans h2, by simp only [List.foldl_cons, List.length_cons]; omega⟩

private lemma foldl_evalPairRaw_hits [FiniteDimensional ℝ E] [StrictConvexSpace ℝ E]
    (hdim : Module.finrank ℝ E = 2) {q C : ℝ} (hq : 0 < q) (hC : 0 < C) {A : Finset E}
    (hA : A.Nonempty) (solveClassic : Finset E → E)
    (hsolve : ∀ B : Finset E, B.Nonempty → B ⊆ A → solveClassic B ∈ optSol q B) (ai : E) :
    ∀ (rest : List E) (best : E × WithTop ℝ × ℕ),
      (best.2.1 ≠ ⊤ → best.2.1 = (cutoffObj q C A best.1 : WithTop ℝ)) →
      ∀ {aj p₁ p₂ c ξ_opt : E}, aj ∈ rest →
      ((ai = p₁ ∧ aj = p₂) ∨ (ai = p₂ ∧ aj = p₁)) →
      p₁ ≠ p₂ → dist p₁ p₂ ^ q ≤ 2 ^ q * C →
      c ∈ Metric.sphere p₁ (C ^ (1 / q)) ∩ Metric.sphere p₂ (C ^ (1 / q)) →
      ξ_opt ∈ cutoffOptSol q C A →
      activePts q C A ξ_opt ∈ fourCandSubsets (activePts q C A c) p₁ p₂ →
        (rest.foldl (fun b x ↦ evalPairRaw q C A solveClassic ai x b) best).2.1 ≤
          (cutoffOptVal q C A : WithTop ℝ) := by
  classical
  intro rest
  induction rest with
  | nil => intro _ _ _ _ _ _ _ haj; simp at haj
  | cons a0 tail ih =>
    intro best hinv aj p₁ p₂ c ξ_opt haj hsymm hp_ne hpow hc_sph hξ_opt hfour
    obtain ⟨h1, _, _⟩ := evalPairRaw_props hdim hC solveClassic ai a0 best hinv
    rcases List.mem_cons.mp haj with rfl | haj_tail
    · have hr_pos : 0 < C ^ (1 / q) := Real.rpow_pos_of_pos hC (1 / q)
      have hai_ne : ai ≠ aj := by
        rcases hsymm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hp_ne
        · exact hp_ne.symm
      have hd_guard : dist ai aj ^ q ≤ 2 ^ q * C := by
        rcases hsymm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hpow
        · rwa [dist_comm]
      have hc_mem : c ∈ (sphereInterFinset ai aj (C ^ (1 / q))).toList := by
        rw [Finset.mem_toList, mem_sphereInterFinset_iff hdim hai_ne hr_pos]
        rcases hsymm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hc_sph
        · exact ⟨hc_sph.2, hc_sph.1⟩
      have hfour_ij : activePts q C A ξ_opt ∈ fourCandSubsets (activePts q C A c) ai aj := by
        rcases hsymm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hfour
        · exact mem_fourCandSubsets_symm hfour
      have hpair_hit :
          (evalPairRaw q C A solveClassic ai aj best).2.1 ≤
            (cutoffOptVal q C A : WithTop ℝ) := by
        have hcond : ai ≠ aj ∧ dist ai aj ^ q ≤ 2 ^ q * C := ⟨hai_ne, hd_guard⟩
        dsimp [evalPairRaw]
        simp only [hcond]
        exact foldl_evalCenterRaw_hits hq hC hA solveClassic hsolve ai aj _ best hinv hc_mem
          hξ_opt hfour_ij
      obtain ⟨_, g2, _⟩ := foldl_evalPairRaw_props hdim hC solveClassic ai tail _ h1
      exact g2.trans hpair_hit
    · exact ih _ h1 haj_tail hsymm hp_ne hpow hc_sph hξ_opt hfour

private lemma dreznerLoopRaw_props [FiniteDimensional ℝ E] [StrictConvexSpace ℝ E]
    (hdim : Module.finrank ℝ E = 2) {q C : ℝ} (hC : 0 < C) (A : Finset E)
    (solveClassic : Finset E → E) :
    ∀ (pts : List E) (best : E × WithTop ℝ × ℕ),
      (best.2.1 ≠ ⊤ → best.2.1 = (cutoffObj q C A best.1 : WithTop ℝ)) →
      let out := dreznerLoopRaw q C A solveClassic pts best
      (out.2.1 ≠ ⊤ → out.2.1 = (cutoffObj q C A out.1 : WithTop ℝ)) ∧
        out.2.1 ≤ best.2.1 ∧ out.2.2 ≤ best.2.2 + 4 * pts.length * (pts.length - 1) := by
  intro pts
  induction pts with
  | nil =>
    intro best hinv
    dsimp [dreznerLoopRaw]
    exact ⟨hinv, le_rfl, by simp⟩
  | cons ai rest ih =>
    intro best hinv
    obtain ⟨h1, h2, h3⟩ :=
      foldl_evalPairRaw_props hdim hC solveClassic ai rest best hinv
    obtain ⟨g1, g2, g3⟩ := ih _ h1
    have hstep := mul_pair_step_eq rest.length
    dsimp [dreznerLoopRaw]
    exact ⟨g1, g2.trans h2, by omega⟩

private lemma dreznerLoopRaw_hits [FiniteDimensional ℝ E] [StrictConvexSpace ℝ E]
    (hdim : Module.finrank ℝ E = 2) {q C : ℝ} (hq : 0 < q) (hC : 0 < C)
    {A : Finset E} (hA : A.Nonempty) (solveClassic : Finset E → E)
    (hsolve : ∀ B : Finset E, B.Nonempty → B ⊆ A → solveClassic B ∈ optSol q B) :
    ∀ (pts : List E) (best : E × WithTop ℝ × ℕ),
      pts.Nodup →
      (best.2.1 ≠ ⊤ → best.2.1 = (cutoffObj q C A best.1 : WithTop ℝ)) →
      ∀ {p₁ p₂ c ξ_opt : E}, p₁ ∈ pts → p₂ ∈ pts → p₁ ≠ p₂ →
      dist p₁ p₂ ^ q ≤ 2 ^ q * C →
      c ∈ Metric.sphere p₁ (C ^ (1 / q)) ∩ Metric.sphere p₂ (C ^ (1 / q)) →
      ξ_opt ∈ cutoffOptSol q C A →
      activePts q C A ξ_opt ∈ fourCandSubsets (activePts q C A c) p₁ p₂ →
        (dreznerLoopRaw q C A solveClassic pts best).2.1 ≤
          (cutoffOptVal q C A : WithTop ℝ) := by
  intro pts
  induction pts with
  | nil => intro _ _ _ _ _ _ _ hp₁; simp at hp₁
  | cons ai rest ih =>
    intro best hnodup hinv p₁ p₂ c ξ_opt hp₁ hp₂ hp_ne hpow hc_sph hξ_opt hfour
    obtain ⟨hai_not, hrest_nodup⟩ := List.nodup_cons.mp hnodup
    obtain ⟨h1, _, _⟩ := foldl_evalPairRaw_props hdim hC solveClassic ai rest best hinv
    rcases List.mem_cons.mp hp₁ with rfl | hp₁_rest
    · have hp₂_rest : p₂ ∈ rest := (List.mem_cons.mp hp₂).resolve_left hp_ne.symm
      have hhit := foldl_evalPairRaw_hits hdim hq hC hA solveClassic hsolve p₁ rest best hinv
        hp₂_rest (Or.inl ⟨rfl, rfl⟩) hp_ne hpow hc_sph hξ_opt hfour
      obtain ⟨_, g2, _⟩ := dreznerLoopRaw_props hdim hC A solveClassic rest _ h1
      exact g2.trans hhit
    · rcases List.mem_cons.mp hp₂ with rfl | hp₂_rest
      · have hhit := foldl_evalPairRaw_hits hdim hq hC hA solveClassic hsolve p₂ rest best hinv
          hp₁_rest (Or.inr ⟨rfl, rfl⟩) hp_ne hpow hc_sph hξ_opt hfour
        obtain ⟨_, g2, _⟩ := dreznerLoopRaw_props hdim hC A solveClassic rest _ h1
        exact g2.trans hhit
      · exact ih _ hrest_nodup h1 hp₁_rest hp₂_rest hp_ne hpow hc_sph hξ_opt hfour

/-- Verbatim-initialization Theorem 6 (`MSS_Location_problems.tex:L402,443`, `dreznerAlgoRaw`):
whenever some optimal solution $\xi_{\mathrm{opt}} \in \mathcal{X}_C^*(\mathcal{A})$ has at least
two active demand points ($|\mathrm{active}_C(\xi_{\mathrm{opt}})| \ge 2$), the verbatim
$\infty$-initialized Algorithm 1 finds $\xi^* \in \mathcal{X}_C^*(\mathcal{A})$ and
$\mathcal{Z}_C^*(\mathcal{A})$ in at most $4 n (n - 1)$ classical solver calls. -/
theorem dreznerAlgoRaw_correct_of_exists_two_active
    [FiniteDimensional ℝ E] [StrictConvexSpace ℝ E]
    (hdim : Module.finrank ℝ E = 2) {q C : ℝ} (hq : 0 < q) (hC : 0 < C)
    {A : Finset E} (hA : A.Nonempty) (hgp : InGeneralSpherePosition (C ^ (1 / q)) A)
    (hex2 : ∃ ξ_opt ∈ cutoffOptSol q C A, 2 ≤ (activePts q C A ξ_opt).card)
    (solveClassic : Finset E → E)
    (hsolve : ∀ B : Finset E, B.Nonempty → B ⊆ A → solveClassic B ∈ optSol q B) :
    let out := dreznerAlgoRaw q C hA solveClassic
    out.barycenter ∈ cutoffOptSol q C A ∧
      out.objVal = (cutoffOptVal q C A : WithTop ℝ) ∧
      out.solverCalls ≤ 4 * A.card * (A.card - 1) := by
  classical
  have _ : Nonempty E := ⟨hA.choose⟩
  set a₁ := hA.choose
  have hinit_inv : (⊤ : WithTop ℝ) ≠ ⊤ → (⊤ : WithTop ℝ) = (cutoffObj q C A a₁ : WithTop ℝ) :=
    fun h ↦ absurd rfl h
  obtain ⟨hinv_out, _, hcalls_out⟩ :=
    dreznerLoopRaw_props hdim hC A solveClassic A.toList (a₁, ⊤, 0) hinit_inv
  rw [Finset.length_toList, zero_add] at hcalls_out
  obtain ⟨ξ_opt, hξ_opt, hcard2⟩ := hex2
  obtain ⟨p₁, hp₁A, p₂, hp₂A, c, hne, hpow, hcsph, _, hfour⟩ :=
    exists_two_sphere_center_activePts_mem_four hdim hq hC hgp ξ_opt hcard2
  have hout_le : (dreznerAlgoRaw q C hA solveClassic).objVal ≤ (cutoffOptVal q C A : WithTop ℝ) :=
    dreznerLoopRaw_hits hdim hq hC hA solveClassic hsolve A.toList (a₁, ⊤, 0) A.nodup_toList
      hinit_inv (Finset.mem_toList.mpr hp₁A) (Finset.mem_toList.mpr hp₂A) hne hpow hcsph hξ_opt
      hfour
  have hne_top : (dreznerAlgoRaw q C hA solveClassic).objVal ≠ ⊤ := by
    intro htop
    rw [htop] at hout_le
    exact not_le_of_gt (WithTop.coe_lt_top _) hout_le
  have heq_obj : (dreznerAlgoRaw q C hA solveClassic).objVal =
      (cutoffObj q C A (dreznerAlgoRaw q C hA solveClassic).barycenter : WithTop ℝ) :=
    hinv_out hne_top
  have hobj_le : cutoffObj q C A (dreznerAlgoRaw q C hA solveClassic).barycenter ≤
      cutoffOptVal q C A := by
    rw [heq_obj] at hout_le
    exact WithTop.coe_le_coe.mp hout_le
  have hobj_ge : cutoffOptVal q C A ≤
      cutoffObj q C A (dreznerAlgoRaw q C hA solveClassic).barycenter :=
    cutoffOptVal_le_cutoffObj hC.le q A _
  have hobj_eq : cutoffObj q C A (dreznerAlgoRaw q C hA solveClassic).barycenter =
      cutoffOptVal q C A := le_antisymm hobj_le hobj_ge
  have hopt_sol : (dreznerAlgoRaw q C hA solveClassic).barycenter ∈ cutoffOptSol q C A := by
    rw [mem_cutoffOptSol_iff_eq_cutoffOptVal hC.le q A]
    exact hobj_eq
  have hval_eq : (dreznerAlgoRaw q C hA solveClassic).objVal = (cutoffOptVal q C A : WithTop ℝ) :=
    heq_obj.trans (congrArg (fun r : ℝ ↦ (r : WithTop ℝ)) hobj_eq)
  exact ⟨hopt_sol, hval_eq, by simpa [dreznerAlgoRaw] using hcalls_out⟩

end DreznerRawProofs

end Papers.arxiv_2203_00910
