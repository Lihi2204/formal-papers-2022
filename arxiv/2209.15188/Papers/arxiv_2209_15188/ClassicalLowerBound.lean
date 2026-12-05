module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haesol Han, Jeonghyeon Shin, Minjin Choi,
   Byung Chan Kim, Soojoon Lee, "Quantum advantage through the magic pentagram problem",
   arXiv:2209.15188, https://arxiv.org/abs/2209.15188, DOI:
   https://doi.org/10.1007/s11128-022-03684-6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Depth
public import Cslib.Probability.PMF
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2209_15188.EntanglementSwapping
import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lightcones and Classical `NC⁰` Circuit Depth Lower Bound

Formalization of Section 4 (`Theorem \ref{MPP_NC0}`, `Eq. (2)` / `\label{eq:depth_bd}`) and
Appendices E and F (Definition 2, Proposition 5 `\label{lem1}`, Lemma 1 `\label{lem2}`) of
Haesol Han, Jeonghyeon Shin, Minjin Choi, Byung Chan Kim, and Soojoon Lee,
"Quantum advantage through the magic pentagram problem" (`arXiv:2209.15188`).

## Scope and main results

Built directly on `Cslib.Circuits.Circuit` (`Cslib.Computability.Circuit.Basic`, `Depth`,
`Program`), allowing arbitrary Boolean gate signatures `σ` of fan-in at most `B` and arbitrary
probability distributions `ρ : PMF R` over randomness seeds:
- **Definition 2** (`IsCorrelated`, `lightcone`, `lightconeSet`): input-output correlation and
  lightcones `L_𝒞(x_i)`, `L_𝒞(I) = ⋃_{x ∈ I} L_𝒞(x)`.
- `card_backwardLightcone_le_pow`: every output bit of a depth-`D`, fan-in-`≤ B` circuit
  (`B ≥ 1`) is correlated with at most `B^D` input bits (bridged from
  `Cslib.Circuits.Program.wireSupport`).
- **Proposition 5 (`\label{lem1}`, `main.tex:726-728`)** (`prop_lem1`): for uniform input from
  `S = ⋃_{k < l} S_{k, l}` (`n ≥ 2`), the disjoint-lightcone event `E` occurs with probability
  at least `1 - (216 / n) * B^(2D)`.
- **Lemma 1 (`\label{lem2}`, `main.tex:740-743`)** (`lemma_lem2`, `lemma_lem2_conditional`):
  conditioned on `E`, the average probability that `𝒞` solves the magic pentagram problem on
  `S` is at most `23/25 ≤ 19/20`.
- **Theorem 2 (`\label{MPP_NC0}`, `main.tex:523-533`)** (`thm_MPP_NC0`, `thm_MPP_NC0_exp`,
  `thm_MPP_NC0_of_pointwise`, `thm_MPP_not_in_NC0`): any classical probabilistic circuit of
  fan-in at most `B` (`B ≥ 2`) solving the magic pentagram problem on `S` with probability
  `p > 19/20` has depth at least `(1/2) log_B ((n / 216) * (p - 19/20))`, so no constant-depth
  bounded-fan-in (`NC⁰`) classical probabilistic circuit family solves the problem.
-/

public section

namespace Papers.arxiv_2209_15188

open Cslib.Circuits

/-! ### Definition 2: Correlated input-output pairs and lightcones (Appendix E) -/

/-- **Definition 2 (Appendix E, `main.tex:699-701`)**:
input bit `a` and output bit `b` of a Boolean map `f : (Fin N → Bool) → (Fin M → Bool)` are
*correlated* if flipping bit `a` of some input changes output bit `b`. -/
def IsCorrelated {N M : ℕ} (f : (Fin N → Bool) → (Fin M → Bool)) (a : Fin N) (b : Fin M) : Prop :=
  ∃ x : Fin N → Bool, f (Function.update x a (!x a)) b ≠ f x b

/-- The **lightcone** `L_𝒞(a)` of input bit `a`: the set of output bits correlated with `a`
(`main.tex:702-704`). -/
noncomputable def lightcone {N M : ℕ} (f : (Fin N → Bool) → (Fin M → Bool)) (a : Fin N) :
    Finset (Fin M) := by
  classical exact Finset.univ.filter fun b => IsCorrelated f a b

/-- The lightcone `L_𝒞(I) = ⋃_{a ∈ I} L_𝒞(a)` of a set `I` of input bits (`main.tex:705-710`). -/
noncomputable def lightconeSet {N M : ℕ} (f : (Fin N → Bool) → (Fin M → Bool))
    (I : Finset (Fin N)) : Finset (Fin M) :=
  I.biUnion (lightcone f)

/-- Backward lightcone of output bit `b`: the set of input bits `a` correlated with `b`. -/
noncomputable def backwardLightcone {N M : ℕ} (f : (Fin N → Bool) → (Fin M → Bool)) (b : Fin M) :
    Finset (Fin N) := by
  classical exact Finset.univ.filter fun a => IsCorrelated f a b

theorem mem_lightcone_iff {N M : ℕ} (f : (Fin N → Bool) → (Fin M → Bool)) (a : Fin N) (b : Fin M) :
    b ∈ lightcone f a ↔ IsCorrelated f a b := by
  classical simp [lightcone]

theorem mem_lightconeSet_iff {N M : ℕ} (f : (Fin N → Bool) → (Fin M → Bool))
    (I : Finset (Fin N)) (b : Fin M) :
    b ∈ lightconeSet f I ↔ ∃ a ∈ I, IsCorrelated f a b := by
  simp [lightconeSet, mem_lightcone_iff]

theorem mem_backwardLightcone_iff {N M : ℕ} (f : (Fin N → Bool) → (Fin M → Bool))
    (a : Fin N) (b : Fin M) :
    a ∈ backwardLightcone f b ↔ IsCorrelated f a b := by
  classical simp [backwardLightcone]

/-- If `x` and `y` agree on every input bit correlated with output bit `b`, then `f x b = f y b`. -/
theorem eval_eq_of_agree_on_backwardLightcone {N M : ℕ}
    (f : (Fin N → Bool) → (Fin M → Bool)) (b : Fin M) (x y : Fin N → Bool)
    (hagree : ∀ a : Fin N, IsCorrelated f a b → x a = y a) :
    f x b = f y b := by
  classical
  let diff (u v : Fin N → Bool) : Finset (Fin N) := Finset.univ.filter fun a => u a ≠ v a
  suffices h : ∀ k : ℕ, ∀ u : Fin N → Bool, (diff u y).card = k →
      (∀ a : Fin N, IsCorrelated f a b → u a = y a) → f u b = f y b from
    h (diff x y).card x rfl hagree
  intro k
  induction k with
  | zero =>
    intro u hk _
    have heq : u = y := by
      funext a
      by_contra hne
      have hmem : a ∈ diff u y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      have hpos : 0 < (diff u y).card := Finset.card_pos.mpr ⟨a, hmem⟩
      omega
    rw [heq]
  | succ k ih =>
    intro u hk hu
    have hne_empty : (diff u y).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, ha⟩ := hne_empty
    have hauy : u a ≠ y a := (Finset.mem_filter.mp ha).2
    have hnotcorr : ¬ IsCorrelated f a b := fun hc => hauy (hu a hc)
    have hya : y a = !u a := by cases h1 : u a <;> cases h2 : y a <;> simp_all
    let u' : Fin N → Bool := Function.update u a (!u a)
    have hstep : f u' b = f u b := by
      by_contra hne
      exact hnotcorr ⟨u, hne⟩
    have hdiff_eq : diff u' y = (diff u y).erase a := by
      ext c
      simp only [diff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, u']
      by_cases hca : c = a
      · subst hca; simp [hya]
      · simp [hca]
    have hcard' : (diff u' y).card = k := by
      rw [hdiff_eq, Finset.card_erase_of_mem ha, hk]
      omega
    have hu' : ∀ c : Fin N, IsCorrelated f c b → u' c = y c := by
      intro c hc
      by_cases hca : c = a
      · subst hca; exact absurd hc hnotcorr
      · simp [u', hca, hu c hc]
    rw [← hstep]
    exact ih u' hcard' hu'

/-- If output bit `b` is outside `lightconeSet f I`, then changing inputs only inside `I`
leaves `f x b` unchanged. -/
theorem eval_eq_of_not_mem_lightconeSet {N M : ℕ}
    (f : (Fin N → Bool) → (Fin M → Bool)) {I : Finset (Fin N)} {b : Fin M}
    (hb : b ∉ lightconeSet f I) (x y : Fin N → Bool)
    (hoff : ∀ a : Fin N, a ∉ I → x a = y a) :
    f x b = f y b := by
  refine eval_eq_of_agree_on_backwardLightcone f b x y fun a ha => ?_
  by_cases haI : a ∈ I
  · exact absurd ((mem_lightconeSet_iff f I b).mpr ⟨a, haI, ha⟩) hb
  · exact hoff a haI

/-! ### Bridging `Cslib.Circuits.Circuit` fan-in and depth to backward lightcone size -/

/-- Every correlated input `a` of output `b` lies in the syntactic `Program.wireSupport` of
`c.outputs b`. -/
theorem mem_wireSupport_of_isCorrelated {σ : Signature} {N M : ℕ}
    (c : Cslib.Circuits.Circuit σ N M) (i : Interpretation σ Bool) {a : Fin N} {b : Fin M}
    (h : IsCorrelated (c.eval i) a b) :
    a ∈ c.program.wireSupport (c.outputs b) := by
  by_contra hnot
  obtain ⟨x, hx⟩ := h
  apply hx
  change c.program.trace i (Function.update x a (!x a)) (c.outputs b) =
    c.program.trace i x (c.outputs b)
  refine c.program.trace_congr i _ _ (c.outputs b) fun a' ha' => ?_
  have hne : a' ≠ a := fun heq => hnot (heq ▸ ha')
  simp [hne]

/-- For a program of fan-in at most `B` (`B ≥ 1`), every wire `w` has syntactic input support of
size at most `B ^ (p.wireDepths w)`. -/
theorem card_wireSupport_le_pow {σ : Signature} {N g B : ℕ} (hB : 1 ≤ B)
    (p : Program σ N g) (hfan : p.FanInAtMost B) (w : Wire N g) :
    (p.wireSupport w).card ≤ B ^ (p.wireDepths w) := by
  induction p with
  | empty =>
    cases w with
    | input a => simp [Program.wireDepths_input]
    | gate j => exact Fin.elim0 j
  | @gate g q line ih =>
    obtain ⟨hfan_q, harity⟩ := hfan
    induction w using Wire.lastCases with
    | castSucc w' =>
      rw [Program.wireSupport_gate_castSucc, Program.wireDepths_gate_castSucc]
      exact ih hfan_q w'
    | last =>
      rw [Program.wireSupport_gate_last, Program.wireDepths_gateWire, Program.depths_gate_last]
      have hpos : 0 < line.depth q.wireDepths := Line.depth_pos line q.wireDepths
      set d := line.depth q.wireDepths - 1 with hd_def
      have hd_eq : line.depth q.wireDepths = d + 1 := by omega
      have hsub : ∀ arg : Fin (σ.Arity line.op), q.wireDepths (line.wires arg) ≤ d :=
        (Line.depth_le_add_one_iff line q.wireDepths).mp (le_of_eq hd_eq)
      rw [hd_eq, Line.inputSupport]
      calc (Finset.univ.biUnion fun arg => q.wireSupport (line.wires arg)).card
          ≤ ∑ arg : Fin (σ.Arity line.op), (q.wireSupport (line.wires arg)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _arg : Fin (σ.Arity line.op), B ^ d := by
            refine Finset.sum_le_sum fun arg _ => ?_
            exact (ih hfan_q (line.wires arg)).trans (Nat.pow_le_pow_right hB (hsub arg))
        _ = σ.Arity line.op * B ^ d := by simp
        _ ≤ B * B ^ d := Nat.mul_le_mul_right _ harity
        _ = B ^ (d + 1) := by rw [pow_succ']

/-- For any circuit `c` of fan-in at most `B` (`B ≥ 1`) and depth at most `D`, every output bit
`b` has backward lightcone of size at most `B ^ D`. -/
theorem card_backwardLightcone_le_pow {σ : Signature} {N M B D : ℕ} (hB : 1 ≤ B)
    (c : Cslib.Circuits.Circuit σ N M) (i : Interpretation σ Bool)
    (hfan : c.FanInAtMost B) (hdepth : c.depth ≤ D) (b : Fin M) :
    (backwardLightcone (c.eval i) b).card ≤ B ^ D := by
  have hsub : backwardLightcone (c.eval i) b ⊆ c.program.wireSupport (c.outputs b) := by
    intro a ha
    rw [mem_backwardLightcone_iff] at ha
    exact mem_wireSupport_of_isCorrelated c i ha
  have hle1 : (c.program.wireSupport (c.outputs b)).card ≤ B ^ (c.outputDepths b) :=
    card_wireSupport_le_pow hB c.program hfan (c.outputs b)
  have hle2 : c.outputDepths b ≤ D := (c.outputDepths_le_depth b).trans hdepth
  exact (Finset.card_le_card hsub).trans (hle1.trans (Nat.pow_le_pow_right hB hle2))

/-! ### Instance subset `S = ⋃_{k < l} S_{k, l}` and disjoint-lightcone event `E` -/

/-- The 3 bit positions of `x_k` (and `z_k`) in `Fin (6 * n)`. -/
def xBlockBits (n : ℕ) (k : Fin n) : Finset (Fin (6 * n)) :=
  Finset.univ.image fun s : Fin 3 => qubitIdx n k false s

/-- The 3 bit positions of `y_l` (and `w_l`) in `Fin (6 * n)`. -/
def yBlockBits (n : ℕ) (l : Fin n) : Finset (Fin (6 * n)) :=
  Finset.univ.image fun s : Fin 3 => qubitIdx n l true s

/-- Disjointness of `instanceInput n k l u v` across all `(k, l) ∈ orderedBlockPairs n` and
`(u, v) : Fin 5 × Fin 5`. -/
theorem instanceInput_injective {n : ℕ} {k₁ l₁ k₂ l₂ : Fin n} {u₁ v₁ u₂ v₂ : Fin 5}
    (h : instanceInput n k₁ l₁ u₁ v₁ = instanceInput n k₂ l₂ u₂ v₂) :
    k₁ = k₂ ∧ l₁ = l₂ ∧ u₁ = u₂ ∧ v₁ = v₂ := by
  have hsplit := congrArg (mppSplit n) h
  rw [Prod.mk.injEq] at hsplit
  have hx (i : Fin n) :
      (if i = k₁ then encodeEdge u₁ else allOnes3) =
      (if i = k₂ then encodeEdge u₂ else allOnes3) := by
    funext s
    have hi := congrFun (congrFun hsplit.1 i) s
    simpa [mppSplit_fst_apply, instanceInput_qubitIdx_false] using hi
  have hy (j : Fin n) :
      (if j = l₁ then encodeEdge v₁ else allOnes3) =
      (if j = l₂ then encodeEdge v₂ else allOnes3) := by
    funext s
    have hj := congrFun (congrFun hsplit.2 j) s
    simpa [mppSplit_snd_apply, instanceInput_qubitIdx_true] using hj
  have hk : k₁ = k₂ := by
    by_contra hne
    have := hx k₁
    rw [ite_eq_left rfl, ite_eq_right hne] at this
    exact encodeEdge_ne_allOnes3 u₁ this
  have hl : l₁ = l₂ := by
    by_contra hne
    have := hy l₁
    rw [ite_eq_left rfl, ite_eq_right hne] at this
    exact encodeEdge_ne_allOnes3 v₁ this
  subst hk; subst hl
  have hu : encodeEdge u₁ = encodeEdge u₂ := by
    have := hx k₁; simpa using this
  have hv : encodeEdge v₁ = encodeEdge v₂ := by
    have := hy l₁; simpa using this
  exact ⟨rfl, rfl, encodeEdge_injective hu, encodeEdge_injective hv⟩

theorem card_instanceSlice (n : ℕ) (k l : Fin n) : (instanceSlice n k l).card = 25 := by
  rw [instanceSlice_eq_image, Finset.card_image_of_injective]
  · decide
  · intro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
    obtain ⟨_, _, rfl, rfl⟩ := instanceInput_injective h
    rfl

theorem pairwiseDisjoint_instanceSlice (n : ℕ) :
    Set.PairwiseDisjoint (orderedBlockPairs n : Set (Fin n × Fin n))
      (fun p => instanceSlice n p.1 p.2) := by
  intro ⟨k₁, l₁⟩ _ ⟨k₂, l₂⟩ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro X h1 h2
  rw [instanceSlice_eq_image, Finset.mem_image] at h1 h2
  obtain ⟨⟨u₁, v₁⟩, _, rfl⟩ := h1
  obtain ⟨⟨u₂, v₂⟩, _, heq⟩ := h2
  obtain ⟨rfl, rfl, _, _⟩ := instanceInput_injective heq
  exact hne rfl

theorem two_mul_card_orderedBlockPairs (n : ℕ) :
    2 * (orderedBlockPairs n).card = n * (n - 1) := by
  have hpart :
      (orderedBlockPairs n).card +
        (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1).card +
        (Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2).card = n * n := by
    let A := orderedBlockPairs n
    let B := Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1
    let C := Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2
    have hAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro p hpA hpB
      exact lt_asymm (mem_orderedBlockPairs_iff.mp hpA) (Finset.mem_filter.mp hpB).2
    have hABC : Disjoint (A ∪ B) C := by
      rw [Finset.disjoint_left]
      intro p hp hc
      simp only [A, B, C, Finset.mem_union, mem_orderedBlockPairs_iff, Finset.mem_filter,
        Finset.mem_univ, true_and] at hp hc
      rcases hp with h | h <;> exact ne_of_lt h (by simp [hc])
    have hunion : (A ∪ B) ∪ C = (Finset.univ : Finset (Fin n × Fin n)) := by
      ext ⟨a, b⟩
      simp only [A, B, C, Finset.mem_union, mem_orderedBlockPairs_iff, Finset.mem_filter,
        Finset.mem_univ, true_and, iff_true]
      rcases lt_trichotomy a b with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
    have hcard := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hABC, Finset.card_union_of_disjoint hAB] at hcard
    simpa [Fintype.card_prod, Fintype.card_fin] using hcard
  have hsym : (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1).card =
      (orderedBlockPairs n).card := by
    refine Finset.card_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, mem_orderedBlockPairs_iff, Finset.mem_filter, Finset.mem_univ,
        true_and, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact hp
    · intro p hp
      simp only [Finset.mem_coe, mem_orderedBlockPairs_iff, Finset.mem_filter, Finset.mem_univ,
        true_and, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact hp
    · intro ⟨_, _⟩ _; rfl
    · intro ⟨_, _⟩ _; rfl
  have hdiag : (Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2).card = n := by
    have heq : (Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2) =
        Finset.univ.image (fun a : Fin n => (a, a)) := by
      ext ⟨a, b⟩; simp [eq_comm]
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
    simp
  rw [hsym, hdiag] at hpart
  cases n with
  | zero => simp [orderedBlockPairs_zero]
  | succ m =>
    have hm : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
    simp only [Nat.add_sub_cancel]
    omega

theorem card_instanceSet (n : ℕ) :
    (instanceSet n).card = 25 * (orderedBlockPairs n).card := by
  rw [instanceSet_eq_biUnion, Finset.card_biUnion (pairwiseDisjoint_instanceSlice n)]
  simp [card_instanceSlice, mul_comm]

theorem instanceSet_nonempty (n : ℕ) (hn : 2 ≤ n) : (instanceSet n).Nonempty := by
  have hcard : 0 < (instanceSet n).card := by
    rw [card_instanceSet]
    have h2 := two_mul_card_orderedBlockPairs n
    have hpos : 0 < n * (n - 1) := Nat.mul_pos (by omega) (by omega)
    omega
  exact Finset.card_pos.mp hcard

/-- Uniform probability distribution over the instance subset `S = ⋃_{k < l} S_{k, l}`
(`main.tex:482-485, 727`). -/
noncomputable def uniformInstancePMF (n : ℕ) (hn : 2 ≤ n) : PMF (Fin (6 * n) → Bool) :=
  Cslib.Probability.PMF.uniformOfFinset (instanceSet n) (instanceSet_nonempty n hn)

/-- Disjoint-lightcone condition for block pair `(k, l)` (`main.tex:718-722`):
`L_𝒞(x_k) ∩ L_𝒞(y_l) = ∅`, `w_l ∉ L_𝒞(x_k)`, and `z_k ∉ L_𝒞(y_l)`. -/
def DisjointLightconePair (n : ℕ) (f : (Fin (6 * n) → Bool) → (Fin (6 * n) → Bool))
    (k l : Fin n) : Prop :=
  Disjoint (lightconeSet f (xBlockBits n k)) (lightconeSet f (yBlockBits n l)) ∧
  Disjoint (yBlockBits n l) (lightconeSet f (xBlockBits n k)) ∧
  Disjoint (xBlockBits n k) (lightconeSet f (yBlockBits n l))

/-- The disjoint-lightcone event `E = ⋃_{k < l} E_{k, l} ⊆ S` (`main.tex:716-723`). -/
def goodEvent (n : ℕ) (f : (Fin (6 * n) → Bool) → (Fin (6 * n) → Bool)) :
    Set (Fin (6 * n) → Bool) :=
  {X | ∃ k l : Fin n, k < l ∧ X ∈ instanceSlice n k l ∧ DisjointLightconePair n f k l}

private theorem uniformInstancePMF_toOuterMeasure_eq_sum_slices {n : ℕ} (hn : 2 ≤ n)
    (E : Set (Fin (6 * n) → Bool)) [DecidablePred (· ∈ E)] :
    ((uniformInstancePMF n hn).toOuterMeasure E).toReal =
      ∑ p ∈ orderedBlockPairs n, ∑ X ∈ instanceSlice n p.1 p.2,
        if X ∈ E then ((instanceSet n).card : ℝ)⁻¹ else 0 := by
  rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
  rw [← Finset.sum_subset (Finset.subset_univ (instanceSet n))]
  · conv_lhs => rw [instanceSet_eq_biUnion, Finset.sum_biUnion (pairwiseDisjoint_instanceSlice n)]
    refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun X hX => ?_
    have hmemS : X ∈ instanceSet n := Finset.mem_biUnion.mpr ⟨p, hp, hX⟩
    have hval : (uniformInstancePMF n hn X).toReal = ((instanceSet n).card : ℝ)⁻¹ := by
      simp [uniformInstancePMF, Cslib.Probability.PMF.uniformOfFinset_apply, hmemS]
    rw [hval]
    by_cases hE : X ∈ E <;> simp [hE]
  · intro X _ hX
    have hval : (uniformInstancePMF n hn X).toReal = 0 := by
      simp [uniformInstancePMF, Cslib.Probability.PMF.uniformOfFinset_apply, hX]
    rw [hval, zero_mul]

/-! ### Proposition 5 (`\label{lem1}`, Appendix E): Lower bound on `Pr[E]` -/

private theorem card_badPairs_le {σ : Signature} {n B D : ℕ} (hB : 1 ≤ B)
    (c : Cslib.Circuits.Circuit σ (6 * n) (6 * n)) (i : Interpretation σ Bool)
    (hfan : c.FanInAtMost B) (hdepth : c.depth ≤ D)
    [DecidablePred fun p : Fin n × Fin n => ¬ DisjointLightconePair n (c.eval i) p.1 p.2] :
    ((orderedBlockPairs n).filter fun p => ¬ DisjointLightconePair n (c.eval i) p.1 p.2).card ≤
      12 * n * B ^ (2 * D) := by
  classical
  set f := c.eval i
  have hback (b : Fin (6 * n)) : (backwardLightcone f b).card ≤ B ^ D :=
    card_backwardLightcone_le_pow hB c i hfan hdepth b
  let badPairs : Finset (Fin n × Fin n) :=
    (orderedBlockPairs n).filter fun p => ¬ DisjointLightconePair n f p.1 p.2
  let bad1 : Finset (Fin n × Fin n) :=
    Finset.univ.biUnion fun u : Fin (6 * n) =>
      (backwardLightcone f u ×ˢ backwardLightcone f u).image fun ab =>
        (((qubitEquiv n).symm ab.1).1, ((qubitEquiv n).symm ab.2).1)
  let bad2 : Finset (Fin n × Fin n) :=
    (Finset.univ : Finset (Fin n × Fin 3)).biUnion fun ls =>
      (backwardLightcone f (qubitIdx n ls.1 true ls.2)).image fun a =>
        (((qubitEquiv n).symm a).1, ls.1)
  let bad3 : Finset (Fin n × Fin n) :=
    (Finset.univ : Finset (Fin n × Fin 3)).biUnion fun ks =>
      (backwardLightcone f (qubitIdx n ks.1 false ks.2)).image fun a =>
        (ks.1, ((qubitEquiv n).symm a).1)
  have hbad_sub : badPairs ⊆ bad1 ∪ (bad2 ∪ bad3) := by
    intro ⟨k, l⟩ hkl
    have hnot : ¬ DisjointLightconePair n f k l := (Finset.mem_filter.mp hkl).2
    simp only [DisjointLightconePair, Finset.disjoint_left, not_and_or, not_forall, not_not] at hnot
    simp only [Finset.mem_union]
    rcases hnot with ⟨u, hu1, hu2⟩ | ⟨u, hu1, hu2⟩ | ⟨u, hu1, hu2⟩
    · left
      rw [mem_lightconeSet_iff] at hu1 hu2
      obtain ⟨a₁, ha₁, hca₁⟩ := hu1
      obtain ⟨a₂, ha₂, hca₂⟩ := hu2
      rw [xBlockBits, Finset.mem_image] at ha₁; obtain ⟨s₁, _, rfl⟩ := ha₁
      rw [yBlockBits, Finset.mem_image] at ha₂; obtain ⟨s₂, _, rfl⟩ := ha₂
      refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, Finset.mem_image.mpr
        ⟨(qubitIdx n k false s₁, qubitIdx n l true s₂),
          Finset.mem_product.mpr ⟨(mem_backwardLightcone_iff f _ _).mpr hca₁,
            (mem_backwardLightcone_iff f _ _).mpr hca₂⟩, ?_⟩⟩
      have h1 : ((qubitEquiv n).symm (qubitIdx n k false s₁)).1 = k :=
        congrArg Prod.fst ((qubitEquiv n).left_inv (k, false, s₁))
      have h2 : ((qubitEquiv n).symm (qubitIdx n l true s₂)).1 = l :=
        congrArg Prod.fst ((qubitEquiv n).left_inv (l, true, s₂))
      exact Prod.ext h1 h2
    · right; left
      rw [yBlockBits, Finset.mem_image] at hu1; obtain ⟨s, _, rfl⟩ := hu1
      rw [mem_lightconeSet_iff] at hu2; obtain ⟨a, ha, hca⟩ := hu2
      rw [xBlockBits, Finset.mem_image] at ha; obtain ⟨s', _, rfl⟩ := ha
      refine Finset.mem_biUnion.mpr ⟨(l, s), Finset.mem_univ _, Finset.mem_image.mpr
        ⟨qubitIdx n k false s', (mem_backwardLightcone_iff f _ _).mpr hca, ?_⟩⟩
      have h1 : ((qubitEquiv n).symm (qubitIdx n k false s')).1 = k :=
        congrArg Prod.fst ((qubitEquiv n).left_inv (k, false, s'))
      exact Prod.ext h1 rfl
    · right; right
      rw [xBlockBits, Finset.mem_image] at hu1; obtain ⟨s, _, rfl⟩ := hu1
      rw [mem_lightconeSet_iff] at hu2; obtain ⟨a, ha, hca⟩ := hu2
      rw [yBlockBits, Finset.mem_image] at ha; obtain ⟨s', _, rfl⟩ := ha
      refine Finset.mem_biUnion.mpr ⟨(k, s), Finset.mem_univ _, Finset.mem_image.mpr
        ⟨qubitIdx n l true s', (mem_backwardLightcone_iff f _ _).mpr hca, ?_⟩⟩
      have h2 : ((qubitEquiv n).symm (qubitIdx n l true s')).1 = l :=
        congrArg Prod.fst ((qubitEquiv n).left_inv (l, true, s'))
      exact Prod.ext rfl h2
  have hcard1 : bad1.card ≤ 6 * n * B ^ (2 * D) := by
    calc bad1.card
        ≤ ∑ u : Fin (6 * n),
            ((backwardLightcone f u ×ˢ backwardLightcone f u).image fun ab =>
              (((qubitEquiv n).symm ab.1).1, ((qubitEquiv n).symm ab.2).1)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ u : Fin (6 * n), (backwardLightcone f u ×ˢ backwardLightcone f u).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ ≤ ∑ _u : Fin (6 * n), B ^ (2 * D) := by
          refine Finset.sum_le_sum fun u _ => ?_
          rw [Finset.card_product, two_mul, pow_add]
          exact Nat.mul_le_mul (hback u) (hback u)
      _ = 6 * n * B ^ (2 * D) := by simp
  have hpow_le : B ^ D ≤ B ^ (2 * D) := Nat.pow_le_pow_right hB (by omega)
  have hcard2 : bad2.card ≤ 3 * n * B ^ (2 * D) := by
    calc bad2.card
        ≤ ∑ ls : Fin n × Fin 3,
            ((backwardLightcone f (qubitIdx n ls.1 true ls.2)).image fun a =>
              (((qubitEquiv n).symm a).1, ls.1)).card := Finset.card_biUnion_le
      _ ≤ ∑ ls : Fin n × Fin 3, (backwardLightcone f (qubitIdx n ls.1 true ls.2)).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ ≤ ∑ _ls : Fin n × Fin 3, B ^ (2 * D) :=
          Finset.sum_le_sum fun ls _ => (hback _).trans hpow_le
      _ = 3 * n * B ^ (2 * D) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            smul_eq_mul]
          ring
  have hcard3 : bad3.card ≤ 3 * n * B ^ (2 * D) := by
    calc bad3.card
        ≤ ∑ ks : Fin n × Fin 3,
            ((backwardLightcone f (qubitIdx n ks.1 false ks.2)).image fun a =>
              (ks.1, ((qubitEquiv n).symm a).1)).card := Finset.card_biUnion_le
      _ ≤ ∑ ks : Fin n × Fin 3, (backwardLightcone f (qubitIdx n ks.1 false ks.2)).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ ≤ ∑ _ks : Fin n × Fin 3, B ^ (2 * D) :=
          Finset.sum_le_sum fun ks _ => (hback _).trans hpow_le
      _ = 3 * n * B ^ (2 * D) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            smul_eq_mul]
          ring
  have h1 := Finset.card_le_card hbad_sub
  have h2 := Finset.card_union_le bad1 (bad2 ∪ bad3)
  have h3 := Finset.card_union_le bad2 bad3
  have hsum12 : 6 * n * B ^ (2 * D) + (3 * n * B ^ (2 * D) + 3 * n * B ^ (2 * D)) =
      12 * n * B ^ (2 * D) := by ring
  have hle : badPairs.card ≤ 12 * n * B ^ (2 * D) := by omega
  convert hle

/-- **Proposition 5 (`\label{lem1}`, `main.tex:726-728`)**:
if an input is chosen uniformly from `S` (`n ≥ 2`), the probability that the disjoint-lightcone
event `E` occurs for a depth-`D`, fan-in-`≤ B` (`B ≥ 1`) circuit `c` is at least
`1 - (216 / n) * B^(2D)`. -/
theorem prop_lem1 {σ : Signature} {n B D : ℕ} (hn : 2 ≤ n) (hB : 1 ≤ B)
    (c : Cslib.Circuits.Circuit σ (6 * n) (6 * n)) (i : Interpretation σ Bool)
    (hfan : c.FanInAtMost B) (hdepth : c.depth ≤ D) :
    1 - (216 : ℝ) / (n : ℝ) * (B : ℝ) ^ (2 * D) ≤
      ((uniformInstancePMF n hn).toOuterMeasure (goodEvent n (c.eval i))).toReal := by
  classical
  set f := c.eval i
  let badPairs : Finset (Fin n × Fin n) :=
    (orderedBlockPairs n).filter fun p => ¬ DisjointLightconePair n f p.1 p.2
  have hcard_bad : badPairs.card ≤ 12 * n * B ^ (2 * D) := card_badPairs_le hB c i hfan hdepth
  -- Relate `Pr[Eᶜ]` to `badPairs.card / (orderedBlockPairs n).card`.
  have hcompl_eq :
      ((uniformInstancePMF n hn).toOuterMeasure (goodEvent n f)ᶜ).toReal =
        (badPairs.card : ℝ) / ((orderedBlockPairs n).card : ℝ) := by
    rw [uniformInstancePMF_toOuterMeasure_eq_sum_slices]
    have hslice (p : Fin n × Fin n) (hp : p ∈ orderedBlockPairs n) :
        (∑ X ∈ instanceSlice n p.1 p.2,
          if X ∈ (goodEvent n f)ᶜ then ((instanceSet n).card : ℝ)⁻¹ else 0) =
        if ¬ DisjointLightconePair n f p.1 p.2 then 25 * ((instanceSet n).card : ℝ)⁻¹ else 0 := by
      have hplt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      have hiff (X : Fin (6 * n) → Bool) (hX : X ∈ instanceSlice n p.1 p.2) :
          X ∈ (goodEvent n f)ᶜ ↔ ¬ DisjointLightconePair n f p.1 p.2 := by
        rw [Set.mem_compl_iff]
        constructor
        · intro hnot hdisj
          exact hnot ⟨p.1, p.2, hplt, hX, hdisj⟩
        · rintro hnot ⟨k, l, _, hXkl, hdisj⟩
          rw [instanceSlice_eq_image, Finset.mem_image] at hX hXkl
          obtain ⟨⟨u₁, v₁⟩, _, rfl⟩ := hX
          obtain ⟨⟨u₂, v₂⟩, _, heq⟩ := hXkl
          obtain ⟨rfl, rfl, _, _⟩ := instanceInput_injective heq
          exact hnot hdisj
      rw [Finset.sum_congr rfl fun X hX => if_congr (hiff X hX) rfl rfl]
      by_cases hbad : ¬ DisjointLightconePair n f p.1 p.2
      · simp only [ite_eq_left hbad, Finset.sum_const, card_instanceSlice, nsmul_eq_mul]
        norm_num
      · simp only [ite_eq_right hbad, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl hslice, ← Finset.sum_filter]
    change (badPairs.sum fun _ => 25 * ((instanceSet n).card : ℝ)⁻¹) = _
    rw [Finset.sum_const, nsmul_eq_mul, card_instanceSet, Nat.cast_mul]
    have hord_pos : (0 : ℝ) < (orderedBlockPairs n).card := by
      have h2 := two_mul_card_orderedBlockPairs n
      have hp : 0 < n * (n - 1) := Nat.mul_pos (by omega) (by omega)
      exact_mod_cast (show 0 < (orderedBlockPairs n).card by omega)
    field_simp
    norm_num
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (uniformInstancePMF n hn)
    (goodEvent n f)
  have hord_ge : (n : ℝ) * ((n : ℝ) - 1) / 2 = ((orderedBlockPairs n).card : ℝ) := by
    have h2 : (2 : ℝ) * ((orderedBlockPairs n).card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      have hnat := two_mul_card_orderedBlockPairs n
      have hcast : (2 * (orderedBlockPairs n).card : ℝ) = (n * (n - 1) : ℕ) := by
        exact_mod_cast hnat
      push_cast at hcast
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hcast
      exact hcast
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hord_pos : (0 : ℝ) < (orderedBlockPairs n).card := by
    rw [← hord_ge]; positivity
  have hbad_le_real : (badPairs.card : ℝ) ≤ 12 * (n : ℝ) * (B : ℝ) ^ (2 * D) := by
    exact_mod_cast hcard_bad
  have hcompl_le :
      ((uniformInstancePMF n hn).toOuterMeasure (goodEvent n f)ᶜ).toReal ≤
        (216 : ℝ) / (n : ℝ) * (B : ℝ) ^ (2 * D) := by
    rw [hcompl_eq, div_le_iff₀ hord_pos, ← hord_ge]
    have h2n : (n : ℝ) ≤ 2 * ((n : ℝ) - 1) := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hB_nonneg : (0 : ℝ) ≤ (B : ℝ) ^ (2 * D) := by positivity
    calc (badPairs.card : ℝ)
        ≤ 12 * (n : ℝ) * (B : ℝ) ^ (2 * D) := hbad_le_real
      _ ≤ 48 * ((n : ℝ) - 1) * (B : ℝ) ^ (2 * D) := by nlinarith
      _ ≤ 108 * ((n : ℝ) - 1) * (B : ℝ) ^ (2 * D) := by nlinarith
      _ = (216 : ℝ) / (n : ℝ) * (B : ℝ) ^ (2 * D) * ((n : ℝ) * ((n : ℝ) - 1) / 2) := by
          field_simp; ring
  linarith

/-! ### Lemma 1 (`\label{lem2}`, Appendix E): Upper bound on solving MPP given `E` -/

/-- On any slice `S_{k, l}` satisfying `DisjointLightconePair n f k l`, the deterministic map `f`
solves the magic pentagram problem on at most `23` of the `25` inputs (`23/25 < 19/20`). -/
theorem card_slice_solve_le_of_disjointLightconePair {n : ℕ}
    (f : (Fin (6 * n) → Bool) → (Fin (6 * n) → Bool)) {k l : Fin n} (hkl : k < l)
    (hdisj : DisjointLightconePair n f k l)
    [DecidablePred fun q : Fin 5 × Fin 5 =>
      IsMPPSolution n (instanceInput n k l q.1 q.2) (f (instanceInput n k l q.1 q.2))] :
    ((Finset.univ : Finset (Fin 5 × Fin 5)).filter fun q : Fin 5 × Fin 5 =>
      IsMPPSolution n (instanceInput n k l q.1 q.2) (f (instanceInput n k l q.1 q.2))).card ≤
      23 := by
  classical
  obtain ⟨hLL, hwLx, hzLy⟩ := hdisj
  -- Step 1: `z_k` depends only on `u` (independent of `v`), and `w_l` depends only on `v`.
  have hzk_indep (u v : Fin 5) (s : Fin 3) :
      f (instanceInput n k l u v) (qubitIdx n k false s) =
        f (instanceInput n k l u 0) (qubitIdx n k false s) := by
    have hnot : qubitIdx n k false s ∉ lightconeSet f (yBlockBits n l) := by
      have hmem : qubitIdx n k false s ∈ xBlockBits n k :=
        Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩
      exact Finset.disjoint_left.mp hzLy hmem
    refine eval_eq_of_not_mem_lightconeSet f hnot _ _ fun a ha => ?_
    let p := (qubitEquiv n).symm a
    have hright : qubitIdx n p.1 p.2.1 p.2.2 = a := (qubitEquiv n).right_inv a
    rw [← hright]
    cases hside : p.2.1
    · simp [instanceInput_qubitIdx_false]
    · have hne : p.1 ≠ l := by
        intro heq; apply ha
        refine Finset.mem_image.mpr ⟨p.2.2, Finset.mem_univ _, ?_⟩
        rw [← heq, ← hside]; exact hright
      simp [instanceInput_qubitIdx_true, hne]
  have hwl_indep (u v : Fin 5) (s : Fin 3) :
      f (instanceInput n k l u v) (qubitIdx n l true s) =
        f (instanceInput n k l 0 v) (qubitIdx n l true s) := by
    have hnot : qubitIdx n l true s ∉ lightconeSet f (xBlockBits n k) := by
      have hmem : qubitIdx n l true s ∈ yBlockBits n l :=
        Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩
      exact Finset.disjoint_left.mp hwLx hmem
    refine eval_eq_of_not_mem_lightconeSet f hnot _ _ fun a ha => ?_
    let p := (qubitEquiv n).symm a
    have hright : qubitIdx n p.1 p.2.1 p.2.2 = a := (qubitEquiv n).right_inv a
    rw [← hright]
    cases hside : p.2.1
    · have hne : p.1 ≠ k := by
        intro heq; apply ha
        refine Finset.mem_image.mpr ⟨p.2.2, Finset.mem_univ _, ?_⟩
        rw [← heq, ← hside]; exact hright
      simp [instanceInput_qubitIdx_false, hne]
    · simp [instanceInput_qubitIdx_true]
  -- Step 2: Every output bit `b : Fin (6 * n)` depends on AT MOST ONE of `u` or `v`, so it
  -- factors as `bitA b u ^^ bitB b v`!
  let bitA (b : Fin (6 * n)) (u : Fin 5) : Bool :=
    if b ∉ lightconeSet f (yBlockBits n l) then f (instanceInput n k l u 0) b else false
  let bitB (b : Fin (6 * n)) (v : Fin 5) : Bool :=
    if b ∉ lightconeSet f (yBlockBits n l) then false else f (instanceInput n k l 0 v) b
  have hbit_factor (b : Fin (6 * n)) (u v : Fin 5) :
      f (instanceInput n k l u v) b = (bitA b u ^^ bitB b v) := by
    by_cases hby : b ∉ lightconeSet f (yBlockBits n l)
    · simp only [bitA, bitB, ite_eq_left hby, Bool.xor_false]
      refine eval_eq_of_not_mem_lightconeSet f hby _ _ fun a ha => ?_
      let p := (qubitEquiv n).symm a
      have hright : qubitIdx n p.1 p.2.1 p.2.2 = a := (qubitEquiv n).right_inv a
      rw [← hright]
      cases hside : p.2.1
      · simp [instanceInput_qubitIdx_false]
      · have hne : p.1 ≠ l := by
          intro heq; apply ha
          refine Finset.mem_image.mpr ⟨p.2.2, Finset.mem_univ _, ?_⟩
          rw [← heq, ← hside]; exact hright
        simp [instanceInput_qubitIdx_true, hne]
    · have hbx : b ∉ lightconeSet f (xBlockBits n k) := by
        intro hmemx
        exact Finset.disjoint_left.mp hLL hmemx (not_not.mp hby)
      simp only [bitA, bitB, ite_eq_right hby, Bool.false_xor]
      refine eval_eq_of_not_mem_lightconeSet f hbx _ _ fun a ha => ?_
      let p := (qubitEquiv n).symm a
      have hright : qubitIdx n p.1 p.2.1 p.2.2 = a := (qubitEquiv n).right_inv a
      rw [← hright]
      cases hside : p.2.1
      · have hne : p.1 ≠ k := by
          intro heq; apply ha
          refine Finset.mem_image.mpr ⟨p.2.2, Finset.mem_univ _, ?_⟩
          rw [← heq, ← hside]; exact hright
        simp [instanceInput_qubitIdx_false, hne]
      · simp [instanceInput_qubitIdx_true]
  -- Step 3: Factor `α` and `β` via `xorRange_xor` and construct Alice/Bob strategies `ha`, `hb`.
  let ha : Fin 5 → Fin 4 → Bool := fun u =>
    complete4 u fun s => f (instanceInput n k l u 0) (qubitIdx n k false s)
  let hb : Fin 5 → Fin 4 → Bool := fun v =>
    complete4 v fun s => f (instanceInput n k l 0 v) (qubitIdx n l true s)
  let αA (u : Fin 5) (s : Fin 3) : Bool :=
    xorRange (fun i => if hi : i < n then bitA (qubitIdx n ⟨i, hi⟩ true s) u else false)
      k.val (l.val - k.val)
  let αB (v : Fin 5) (s : Fin 3) : Bool :=
    xorRange (fun i => if hi : i < n then bitB (qubitIdx n ⟨i, hi⟩ true s) v else false)
      k.val (l.val - k.val)
  let βA (u : Fin 5) (s : Fin 3) : Bool :=
    xorRange (fun i => if hi : i + 1 < n then bitA (qubitIdx n ⟨i + 1, hi⟩ false s) u else false)
      k.val (l.val - k.val)
  let βB (v : Fin 5) (s : Fin 3) : Bool :=
    xorRange (fun i => if hi : i + 1 < n then bitB (qubitIdx n ⟨i + 1, hi⟩ false s) v else false)
      k.val (l.val - k.val)
  have hsub :
      ((Finset.univ : Finset (Fin 5 × Fin 5)).filter fun q =>
        IsMPPSolution n (instanceInput n k l q.1 q.2) (f (instanceInput n k l q.1 q.2))) ⊆
      ((Finset.univ : Finset (Fin 5 × Fin 5)).filter fun q =>
        fullGeneralizedAccepts
          (fun s => αA q.1 s ^^ αB q.2 s) (fun s => βA q.1 s ^^ βB q.2 s)
          q.1 q.2 (ha q.1) (hb q.2)) := by
    intro ⟨u, v⟩ hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    have hacc := isMPPSolution_implies_fullGeneralizedAccepts hkl u v
      (f (instanceInput n k l u v)) hq
    dsimp only at hacc
    have hα_eq :
        (fun s => xorRange (fun i => if hi : i < n then
            (mppSplit n (f (instanceInput n k l u v))).2 ⟨i, hi⟩ s else false)
            k.val (l.val - k.val)) =
        (fun s => αA u s ^^ αB v s) := by
      funext s
      rw [← xorRange_xor]
      congr 1; funext i
      by_cases hi : i < n
      · simp only [dite_eq_left hi, mppSplit_snd_apply, hbit_factor]
      · simp [hi]
    have hβ_eq :
        (fun s => xorRange (fun i => if hi : i + 1 < n then
            (mppSplit n (f (instanceInput n k l u v))).1 ⟨i + 1, hi⟩ s else false)
            k.val (l.val - k.val)) =
        (fun s => βA u s ^^ βB v s) := by
      funext s
      rw [← xorRange_xor]
      congr 1; funext i
      by_cases hi : i + 1 < n
      · simp only [dite_eq_left hi, mppSplit_fst_apply, hbit_factor]
      · simp [hi]
    have hza : complete4 u ((mppSplit n (f (instanceInput n k l u v))).1 k) = ha u := by
      congr 1; funext s; exact hzk_indep u v s
    have hwb : complete4 v ((mppSplit n (f (instanceInput n k l u v))).2 l) = hb v := by
      congr 1; funext s; exact hwl_indep u v s
    rwa [hα_eq, hβ_eq, hza, hwb] at hacc
  exact (Finset.card_le_card hsub).trans
    (card_fullGeneralizedAccepts_factorized_le ha hb αA βA αB βB)

/-- **Lemma 1 (`\label{lem2}`, `main.tex:740-743`)** (joint probability form, sharp `23/25` bound):
for any deterministic `f` on `n ≥ 2` blocks,
`Pr_{X ∼ Unif(S)}[f solves MPP ∧ X ∈ E] ≤ (23/25) * Pr[E]`. -/
theorem lemma_lem2_joint_sharp {n : ℕ} (hn : 2 ≤ n)
    (f : (Fin (6 * n) → Bool) → (Fin (6 * n) → Bool)) :
    ((uniformInstancePMF n hn).toOuterMeasure
        ({X | IsMPPSolution n X (f X)} ∩ goodEvent n f)).toReal ≤
      (23 / 25 : ℝ) * ((uniformInstancePMF n hn).toOuterMeasure (goodEvent n f)).toReal := by
  classical
  let goodPairs : Finset (Fin n × Fin n) :=
    (orderedBlockPairs n).filter fun p => DisjointLightconePair n f p.1 p.2
  have hE_eq :
      ((uniformInstancePMF n hn).toOuterMeasure (goodEvent n f)).toReal =
        (goodPairs.card : ℝ) * (25 * ((instanceSet n).card : ℝ)⁻¹) := by
    rw [uniformInstancePMF_toOuterMeasure_eq_sum_slices]
    have hslice (p : Fin n × Fin n) (hp : p ∈ orderedBlockPairs n) :
        (∑ X ∈ instanceSlice n p.1 p.2,
          if X ∈ goodEvent n f then ((instanceSet n).card : ℝ)⁻¹ else 0) =
        if DisjointLightconePair n f p.1 p.2 then 25 * ((instanceSet n).card : ℝ)⁻¹ else 0 := by
      have hplt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      have hiff (X : Fin (6 * n) → Bool) (hX : X ∈ instanceSlice n p.1 p.2) :
          X ∈ goodEvent n f ↔ DisjointLightconePair n f p.1 p.2 := by
        constructor
        · rintro ⟨k, l, _, hXkl, hdisj⟩
          rw [instanceSlice_eq_image, Finset.mem_image] at hX hXkl
          obtain ⟨⟨u₁, v₁⟩, _, rfl⟩ := hX
          obtain ⟨⟨u₂, v₂⟩, _, heq⟩ := hXkl
          obtain ⟨rfl, rfl, _, _⟩ := instanceInput_injective heq
          exact hdisj
        · intro hdisj; exact ⟨p.1, p.2, hplt, hX, hdisj⟩
      rw [Finset.sum_congr rfl fun X hX => if_congr (hiff X hX) rfl rfl]
      by_cases hdisj : DisjointLightconePair n f p.1 p.2
      · simp only [ite_eq_left hdisj, Finset.sum_const, card_instanceSlice, nsmul_eq_mul]
        norm_num
      · simp only [ite_eq_right hdisj, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl hslice, ← Finset.sum_filter]
    change (goodPairs.sum fun _ => 25 * ((instanceSet n).card : ℝ)⁻¹) = _
    rw [Finset.sum_const, nsmul_eq_mul]
  have hJ_le :
      ((uniformInstancePMF n hn).toOuterMeasure
          ({X | IsMPPSolution n X (f X)} ∩ goodEvent n f)).toReal ≤
        (goodPairs.card : ℝ) * (23 * ((instanceSet n).card : ℝ)⁻¹) := by
    rw [uniformInstancePMF_toOuterMeasure_eq_sum_slices]
    have hslice (p : Fin n × Fin n) (hp : p ∈ orderedBlockPairs n) :
        (∑ X ∈ instanceSlice n p.1 p.2,
          if X ∈ {X | IsMPPSolution n X (f X)} ∩ goodEvent n f
          then ((instanceSet n).card : ℝ)⁻¹ else 0) ≤
        if DisjointLightconePair n f p.1 p.2 then 23 * ((instanceSet n).card : ℝ)⁻¹ else 0 := by
      have hplt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      by_cases hdisj : DisjointLightconePair n f p.1 p.2
      · rw [ite_eq_left hdisj]
        rw [instanceSlice_eq_image, Finset.sum_image (fun ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h => by
          obtain ⟨_, _, rfl, rfl⟩ := instanceInput_injective h; rfl)]
        have hterm (q : Fin 5 × Fin 5) :
            (if instanceInput n p.1 p.2 q.1 q.2 ∈
                {X | IsMPPSolution n X (f X)} ∩ goodEvent n f
             then ((instanceSet n).card : ℝ)⁻¹ else 0) =
            if IsMPPSolution n (instanceInput n p.1 p.2 q.1 q.2)
                (f (instanceInput n p.1 p.2 q.1 q.2))
            then ((instanceSet n).card : ℝ)⁻¹ else 0 := by
          have hmemSlice : instanceInput n p.1 p.2 q.1 q.2 ∈ instanceSlice n p.1 p.2 :=
            Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩
          have hmemE : instanceInput n p.1 p.2 q.1 q.2 ∈ goodEvent n f :=
            ⟨p.1, p.2, hplt, hmemSlice, hdisj⟩
          exact if_congr ⟨fun h => h.1, fun h => ⟨h, hmemE⟩⟩ rfl rfl
        rw [Finset.sum_congr rfl fun q _ => hterm q, ← Finset.sum_filter, Finset.sum_const,
          nsmul_eq_mul]
        have hle23 : (((Finset.univ : Finset (Fin 5 × Fin 5)).filter fun q : Fin 5 × Fin 5 =>
            IsMPPSolution n (instanceInput n p.1 p.2 q.1 q.2)
              (f (instanceInput n p.1 p.2 q.1 q.2))).card : ℝ) ≤ 23 := by
          exact_mod_cast card_slice_solve_le_of_disjointLightconePair f hplt hdisj
        have hinv_nn : (0 : ℝ) ≤ ((instanceSet n).card : ℝ)⁻¹ := by positivity
        exact mul_le_mul_of_nonneg_right hle23 hinv_nn
      · rw [ite_eq_right hdisj]
        refine le_of_eq (Finset.sum_eq_zero fun X hX => ?_)
        have hnotE : X ∉ goodEvent n f := by
          rintro ⟨k, l, _, hXkl, hd⟩
          rw [instanceSlice_eq_image, Finset.mem_image] at hX hXkl
          obtain ⟨⟨u₁, v₁⟩, _, rfl⟩ := hX
          obtain ⟨⟨u₂, v₂⟩, _, heq⟩ := hXkl
          obtain ⟨rfl, rfl, _, _⟩ := instanceInput_injective heq
          exact hdisj hd
        exact ite_eq_right fun h => hnotE h.2
    refine (Finset.sum_le_sum hslice).trans (le_of_eq ?_)
    rw [← Finset.sum_filter]
    change (goodPairs.sum fun _ => 23 * ((instanceSet n).card : ℝ)⁻¹) = _
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [hE_eq]
  calc _ ≤ (goodPairs.card : ℝ) * (23 * ((instanceSet n).card : ℝ)⁻¹) := hJ_le
    _ = (23 / 25 : ℝ) * ((goodPairs.card : ℝ) * (25 * ((instanceSet n).card : ℝ)⁻¹)) := by ring

/-- **Lemma 1 (`\label{lem2}`, `main.tex:740-743`)** (conditional probability form):
assuming the disjoint-lightcone event `E` occurs with positive probability for a uniformly random
input from `S`, the conditional probability that `f` solves the magic pentagram problem given `E`
is at most `19/20` (and in fact at most `23/25`). -/
theorem lemma_lem2 {n : ℕ} (hn : 2 ≤ n)
    (f : (Fin (6 * n) → Bool) → (Fin (6 * n) → Bool))
    (hE : 0 < ((uniformInstancePMF n hn).toOuterMeasure (goodEvent n f)).toReal) :
    ((uniformInstancePMF n hn).toOuterMeasure
        ({X | IsMPPSolution n X (f X)} ∩ goodEvent n f)).toReal /
      ((uniformInstancePMF n hn).toOuterMeasure (goodEvent n f)).toReal ≤ 19 / 20 := by
  rw [div_le_iff₀ hE]
  have h1 := lemma_lem2_joint_sharp hn f
  linarith

/-! ### Theorem 2 (`\label{MPP_NC0}`, Section 4 & Appendix F): Depth lower bound and `MPP ∉ NC⁰` -/

/-- Deterministic success probability upper bound (Appendix F, `main.tex:750-756`):
any deterministic depth-`D`, fan-in-`≤ B` (`B ≥ 1`) circuit solves MPP on a uniform input from
`S` with probability at most `19/20 + 216 * B^(2D) / n`. -/
theorem det_mpp_solve_prob_le {σ : Signature} {n B D : ℕ} (hn : 2 ≤ n) (hB : 1 ≤ B)
    (c : Cslib.Circuits.Circuit σ (6 * n) (6 * n)) (i : Interpretation σ Bool)
    (hfan : c.FanInAtMost B) (hdepth : c.depth ≤ D) :
    ((uniformInstancePMF n hn).toOuterMeasure
        {X | IsMPPSolution n X (c.eval i X)}).toReal ≤
      19 / 20 + (216 : ℝ) * (B : ℝ) ^ (2 * D) / (n : ℝ) := by
  classical
  set μ := uniformInstancePMF n hn
  set A : Set (Fin (6 * n) → Bool) := {X | IsMPPSolution n X (c.eval i X)}
  set E : Set (Fin (6 * n) → Bool) := goodEvent n (c.eval i)
  have hsplit : (μ.toOuterMeasure A).toReal ≤
      (μ.toOuterMeasure (A ∩ E)).toReal + (μ.toOuterMeasure Eᶜ).toReal := by
    have hsub : A ⊆ (A ∩ E) ∪ Eᶜ := fun X hX => by
      by_cases hXE : X ∈ E
      · exact Or.inl ⟨hX, hXE⟩
      · exact Or.inr hXE
    have hmono : μ.toOuterMeasure A ≤ μ.toOuterMeasure (A ∩ E) + μ.toOuterMeasure Eᶜ :=
      (MeasureTheory.measure_mono (μ := μ.toOuterMeasure) hsub).trans
        (MeasureTheory.measure_union_le (A ∩ E) Eᶜ)
    have hto := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top μ _,
        Cslib.Probability.PMF.toOuterMeasure_ne_top μ _⟩) hmono
    rwa [ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top μ _)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top μ _)] at hto
  have hJ := lemma_lem2_joint_sharp hn (c.eval i)
  have hE_le_one : (μ.toOuterMeasure E).toReal ≤ 1 :=
    (ENNReal.toReal_mono ENNReal.one_ne_top
      (Cslib.Probability.PMF.toOuterMeasure_le_one μ E)).trans_eq ENNReal.toReal_one
  have hE_ge := prop_lem1 hn hB c i hfan hdepth
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ E
  have hEc_le : (μ.toOuterMeasure Eᶜ).toReal ≤ (216 : ℝ) / (n : ℝ) * (B : ℝ) ^ (2 * D) := by
    linarith
  have hdiv : (216 : ℝ) / (n : ℝ) * (B : ℝ) ^ (2 * D) =
      (216 : ℝ) * (B : ℝ) ^ (2 * D) / (n : ℝ) := by ring
  linarith

/-- Average success probability of a classical probabilistic circuit `(ρ, C)` (a distribution `ρ`
over deterministic circuits `C r` of fan-in `≤ B` and depth `≤ D`) on a uniform input from `S`. -/
noncomputable def probCircuitSuccessProb {σ : Signature} {R : Type*} {n : ℕ} (hn : 2 ≤ n)
    (i : Interpretation σ Bool) (ρ : PMF R)
    (C : R → Cslib.Circuits.Circuit σ (6 * n) (6 * n)) : ℝ :=
  ((ρ.bind fun r => (uniformInstancePMF n hn).map fun X => (X, (C r).eval i X)).toOuterMeasure
    {q | IsMPPSolution n q.1 q.2}).toReal

/-- Averaging over randomness: any classical probabilistic circuit of fan-in `≤ B` (`B ≥ 1`) and
depth `≤ D` succeeds on a uniform input from `S` with probability at most
`19/20 + 216 * B^(2D) / n`. -/
theorem probCircuitSuccessProb_le {σ : Signature} {R : Type*} {n B D : ℕ}
    (hn : 2 ≤ n) (hB : 1 ≤ B) (i : Interpretation σ Bool) (ρ : PMF R)
    (C : R → Cslib.Circuits.Circuit σ (6 * n) (6 * n))
    (hfan : ∀ r, (C r).FanInAtMost B) (hdepth : ∀ r, (C r).depth ≤ D) :
    probCircuitSuccessProb hn i ρ C ≤
      19 / 20 + (216 : ℝ) * (B : ℝ) ^ (2 * D) / (n : ℝ) := by
  set M : ℝ := 19 / 20 + (216 : ℝ) * (B : ℝ) ^ (2 * D) / (n : ℝ)
  have hM_nn : 0 ≤ M := by positivity
  rw [probCircuitSuccessProb]
  refine ENNReal.toReal_le_of_le_ofReal hM_nn ?_
  rw [PMF.toOuterMeasure_bind_apply]
  calc ∑' r, ρ r * ((uniformInstancePMF n hn).map fun X => (X, (C r).eval i X)).toOuterMeasure
        {q | IsMPPSolution n q.1 q.2}
      ≤ ∑' r, ρ r * ENNReal.ofReal M := by
        refine tsum_le_tsum fun r => mul_le_mul_right ?_ (ρ r)
        rw [PMF.toOuterMeasure_map_apply,
          ← ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
        exact ENNReal.ofReal_le_ofReal (det_mpp_solve_prob_le hn hB (C r) i (hfan r) (hdepth r))
    _ = ENNReal.ofReal M := by
        rw [ENNReal.tsum_mul_right, ρ.tsum_coe, one_mul]

/-- **Theorem 2 (`\label{MPP_NC0}`, exponential form, Appendix F `main.tex:759`)**:
if a classical probabilistic circuit of fan-in at most `B` (`B ≥ 1`) and depth at most `D`
solves the magic pentagram problem with probability `p` on a uniformly random input from `S`
(`n ≥ 2`), then `B^(2D) ≥ (n / 216) * (p - 19/20)`. -/
theorem thm_MPP_NC0_exp {σ : Signature} {R : Type*} {n B D : ℕ}
    (hn : 2 ≤ n) (hB : 1 ≤ B) (i : Interpretation σ Bool) (ρ : PMF R)
    (C : R → Cslib.Circuits.Circuit σ (6 * n) (6 * n))
    (hfan : ∀ r, (C r).FanInAtMost B) (hdepth : ∀ r, (C r).depth ≤ D)
    {p : ℝ} (hsolve : p ≤ probCircuitSuccessProb hn i ρ C) :
    (n : ℝ) / 216 * (p - 19 / 20) ≤ (B : ℝ) ^ (2 * D) := by
  have hle := hsolve.trans (probCircuitSuccessProb_le hn hB i ρ C hfan hdepth)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h1 : p - 19 / 20 ≤ (216 : ℝ) * (B : ℝ) ^ (2 * D) / (n : ℝ) := by linarith
  have h2 : (n : ℝ) * (p - 19 / 20) ≤ 216 * (B : ℝ) ^ (2 * D) := by
    have := mul_le_mul_of_nonneg_left h1 (le_of_lt hn_pos)
    rwa [mul_div_cancel₀ _ (ne_of_gt hn_pos)] at this
  linarith

/-- **Theorem 2 (`\label{MPP_NC0}`, `Eq. (2)` / `\label{eq:depth_bd}`, `main.tex:523-533`)**:
let `𝒞` be a classical probabilistic circuit with `6n`-bit inputs, `6n`-bit outputs, and gates
of fan-in at most `B` (`B ≥ 2`), solving the magic pentagram problem with probability `p > 19/20`
for a uniformly random input from `S` (`n ≥ 2`). Then the depth `D` of `𝒞` satisfies
`D ≥ (1/2) * log_B ((n / 216) * (p - 19/20))`. -/
theorem thm_MPP_NC0 {σ : Signature} {R : Type*} {n B D : ℕ}
    (hn : 2 ≤ n) (hB : 2 ≤ B) (i : Interpretation σ Bool) (ρ : PMF R)
    (C : R → Cslib.Circuits.Circuit σ (6 * n) (6 * n))
    (hfan : ∀ r, (C r).FanInAtMost B) (hdepth : ∀ r, (C r).depth ≤ D)
    {p : ℝ} (hp : 19 / 20 < p) (hsolve : p ≤ probCircuitSuccessProb hn i ρ C) :
    (1 / 2 : ℝ) * Real.logb (B : ℝ) ((n : ℝ) / 216 * (p - 19 / 20)) ≤ (D : ℝ) := by
  have hexp := thm_MPP_NC0_exp hn (by omega : 1 ≤ B) i ρ C hfan hdepth hsolve
  have hB1 : (1 : ℝ) < (B : ℝ) := by exact_mod_cast (show 1 < B by omega)
  have harg_pos : 0 < (n : ℝ) / 216 * (p - 19 / 20) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hp' : 0 < p - 19 / 20 := by linarith
    positivity
  have hlog : Real.logb (B : ℝ) ((n : ℝ) / 216 * (p - 19 / 20)) ≤
      Real.logb (B : ℝ) ((B : ℝ) ^ (2 * D)) :=
    Real.logb_le_logb_of_le hB1 harg_pos hexp
  have hpow : Real.logb (B : ℝ) ((B : ℝ) ^ (2 * D)) = (2 * D : ℝ) := by
    rw [Real.logb_pow, Real.logb_self_eq_one hB1, mul_one]
    push_cast
    rfl
  rw [hpow] at hlog
  linarith

/-- Pointwise-to-average corollary of Theorem 2: if a classical probabilistic circuit solves the
magic pentagram problem with probability at least `p > 19/20` on *every* input `X ∈ S`, then it
also satisfies the depth lower bound `D ≥ (1/2) log_B ((n / 216) * (p - 19/20))`. -/
theorem thm_MPP_NC0_of_pointwise {σ : Signature} {R : Type*} {n B D : ℕ}
    (hn : 2 ≤ n) (hB : 2 ≤ B) (i : Interpretation σ Bool) (ρ : PMF R)
    (C : R → Cslib.Circuits.Circuit σ (6 * n) (6 * n))
    (hfan : ∀ r, (C r).FanInAtMost B) (hdepth : ∀ r, (C r).depth ≤ D)
    {p : ℝ} (hp : 19 / 20 < p)
    (hpt : ∀ X ∈ instanceSet n,
      p ≤ mppSuccessProbOn n (ρ.map fun r => (C r).eval i X) X) :
    (1 / 2 : ℝ) * Real.logb (B : ℝ) ((n : ℝ) / 216 * (p - 19 / 20)) ≤ (D : ℝ) := by
  refine thm_MPP_NC0 hn hB i ρ C hfan hdepth hp ?_
  rw [probCircuitSuccessProb]
  have hp_nn : 0 ≤ p := by linarith
  have hge : ENNReal.ofReal p ≤
      (ρ.bind fun r => (uniformInstancePMF n hn).map fun X => (X, (C r).eval i X)).toOuterMeasure
        {q | IsMPPSolution n q.1 q.2} := by
    rw [PMF.toOuterMeasure_bind_apply]
    simp_rw [PMF.toOuterMeasure_map_apply]
    have hpre (r : R) :
        (fun X => (X, (C r).eval i X)) ⁻¹' {q | IsMPPSolution n q.1 q.2} =
        {X | IsMPPSolution n X ((C r).eval i X)} := rfl
    simp_rw [hpre]
    have hswap :
        ∑' r, ρ r * (uniformInstancePMF n hn).toOuterMeasure
          {X | IsMPPSolution n X ((C r).eval i X)} =
        ∑' X, (uniformInstancePMF n hn) X *
          (ρ.map fun r => (C r).eval i X).toOuterMeasure {Z | IsMPPSolution n X Z} := by
      calc ∑' r, ρ r * (uniformInstancePMF n hn).toOuterMeasure
              {X | IsMPPSolution n X ((C r).eval i X)}
          = ∑' r, ∑' X, ρ r * ((uniformInstancePMF n hn) X *
              ({X' | IsMPPSolution n X' ((C r).eval i X')} : Set (Fin (6 * n) → Bool)).indicator
                (1 : (Fin (6 * n) → Bool) → ENNReal) X) := by
            refine tsum_congr fun r => ?_
            rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator, ← ENNReal.tsum_mul_left]
        _ = ∑' X, ∑' r, (uniformInstancePMF n hn) X * (ρ r *
              ({r' | IsMPPSolution n X ((C r').eval i X)} : Set R).indicator
                (1 : R → ENNReal) r) := by
            rw [tsum_comm]
            refine tsum_congr fun X => tsum_congr fun r => ?_
            have hind :
                ({X' | IsMPPSolution n X' ((C r).eval i X')} : Set (Fin (6 * n) → Bool)).indicator
                  (1 : (Fin (6 * n) → Bool) → ENNReal) X =
                ({r' | IsMPPSolution n X ((C r').eval i X)} : Set R).indicator
                  (1 : R → ENNReal) r := by
              by_cases h : IsMPPSolution n X ((C r).eval i X) <;> simp [h]
            rw [hind]; ring
        _ = ∑' X, (uniformInstancePMF n hn) X *
              (ρ.map fun r => (C r).eval i X).toOuterMeasure {Z | IsMPPSolution n X Z} := by
            refine tsum_congr fun X => ?_
            rw [PMF.toOuterMeasure_map_apply,
              Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator, ENNReal.tsum_mul_left]
            rfl
    rw [hswap]
    calc ENNReal.ofReal p
        = ∑' X, (uniformInstancePMF n hn) X * ENNReal.ofReal p := by
          rw [ENNReal.tsum_mul_right, (uniformInstancePMF n hn).tsum_coe, one_mul]
      _ ≤ ∑' X, (uniformInstancePMF n hn) X *
            (ρ.map fun r => (C r).eval i X).toOuterMeasure {Z | IsMPPSolution n X Z} := by
          refine tsum_le_tsum fun X => ?_
          by_cases hX : X ∈ instanceSet n
          · refine mul_le_mul_right ?_ _
            have hle := hpt X hX
            rw [mppSuccessProbOn_eq_toOuterMeasure] at hle
            rw [← ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
            exact ENNReal.ofReal_le_ofReal hle
          · have h0 : uniformInstancePMF n hn X = 0 := by
              simp [uniformInstancePMF, Cslib.Probability.PMF.uniformOfFinset_apply, hX]
            rw [h0, zero_mul, zero_mul]
  have hto := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hge
  rwa [ENNReal.toReal_ofReal hp_nn] at hto

private theorem program_fanInAtMost_mono {σ : Signature} {N g B₁ B₂ : ℕ} (h : B₁ ≤ B₂)
    {p : Program σ N g} (hp : p.FanInAtMost B₁) : p.FanInAtMost B₂ := by
  induction p with
  | empty => trivial
  | gate q line ih => exact ⟨ih hp.1, hp.2.trans h⟩

/-- **Separation corollary (`main.tex:535-536`)**:
no constant-depth, bounded-fan-in (`NC⁰`) classical probabilistic circuit family can solve the
magic pentagram problem on `S` with probability `p > 19/20` (in particular, with certainty
`p = 1`) for all input sizes `n ≥ 2`. -/
theorem thm_MPP_not_in_NC0 {σ : Signature} (i : Interpretation σ Bool) (B D : ℕ)
    {p : ℝ} (hp : 19 / 20 < p) :
    ¬ ∀ (n : ℕ) (hn : 2 ≤ n),
      ∃ (R : Type) (ρ : PMF R) (C : R → Cslib.Circuits.Circuit σ (6 * n) (6 * n)),
        (∀ r, (C r).FanInAtMost B) ∧ (∀ r, (C r).depth ≤ D) ∧
          p ≤ probCircuitSuccessProb hn i ρ C := by
  intro hall
  let B' := max B 1
  have hB' : 1 ≤ B' := le_max_right B 1
  have hpos : 0 < p - 19 / 20 := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (216 * (B' : ℝ) ^ (2 * D) / (p - 19 / 20))
  let n := max N 2
  have hn : 2 ≤ n := le_max_right N 2
  obtain ⟨R, ρ, C, hfan, hdepth, hsolve⟩ := hall n hn
  have hfan' : ∀ r, (C r).FanInAtMost B' := fun r =>
    program_fanInAtMost_mono (le_max_left B 1) (hfan r)
  have hexp := thm_MPP_NC0_exp hn hB' i ρ C hfan' hdepth hsolve
  have hn_gt : 216 * (B' : ℝ) ^ (2 * D) / (p - 19 / 20) < (n : ℝ) :=
    hN.trans_le (by exact_mod_cast le_max_left N 2)
  have hmul : 216 * (B' : ℝ) ^ (2 * D) < (n : ℝ) * (p - 19 / 20) := by
    have := mul_lt_mul_of_pos_right hn_gt hpos
    rwa [div_mul_cancel₀ _ (ne_of_gt hpos)] at this
  linarith

/-! ### Joint non-vacuity witness on intended-domain objects -/

/-- Non-vacuity witness showing the hypotheses of Theorem 1 and Theorem 2 (quantum `QNC⁰`
solution and classical circuit bounds) are jointly inhabited on the non-degenerate domain
`n = 2`, `B = 2`, `D = 0` (`12`-qubit magic pentagram problem). -/
theorem mpp_nonvacuity_witness :
    ∃ (X Z : Fin (6 * 2) → Bool),
      X ∈ instanceSet 2 ∧
      IsMPPSolution 2 X Z ∧
      (mppLayeredCircuit 2 X).depth = 14 ∧
      (mppLayeredCircuit 2 X).MaxArityLe 2 := by
  let X := instanceInput 2 0 1 0 1
  have hX : X ∈ instanceSet 2 :=
    Finset.mem_biUnion.mpr ⟨(0, 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩,
      Finset.mem_image.mpr ⟨(0, 1), Finset.mem_univ _, rfl⟩⟩
  have hthm1 := thm_mpp_in_QNC0 2 X
  have hex : ∃ Z : Fin (6 * 2) → Bool, IsMPPSolution 2 X Z := by
    by_contra hnone
    push Not at hnone
    have h0 : mppSuccessProbOn 2 (Cslib.Quantum.Circuit.measure
        (mppLayeredCircuit 2 X).toCircuit (fun _ => false)) X = 0 := by
      rw [mppSuccessProbOn_eq_toOuterMeasure]
      have hemp : {Z : Fin (6 * 2) → Bool | IsMPPSolution 2 X Z} = ∅ := by
        ext Z; simp [hnone Z]
      rw [hemp]; simp
    linarith [hthm1.2.2]
  obtain ⟨Z, hZ⟩ := hex
  exact ⟨X, Z, hX, hZ, hthm1.1, hthm1.2.1⟩

end Papers.arxiv_2209_15188
