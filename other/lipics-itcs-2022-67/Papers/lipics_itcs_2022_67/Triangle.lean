module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Ezra and Ron D. Rothblum, "Small
   Circuits Imply Efficient Arthur-Merlin Protocols", lipics-itcs-2022-67, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2022.67. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2022_67.Streaming
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `AM[2]-DS` Protocol for `⊕Triangle` (Definition 10 and Theorem 11)

This module formalizes Section 2.4 of Michael Ezra $\square$ (ITCS 2022):
- **Definition 10**: The `⊕Triangle` problem on arbitrary-order duplicate-free edge streams of
  simple `n`-vertex graphs (`IsValidEdgeStream`, `edgeIndicator`, `triangleParity`,
  `langTriangleParity`).
- **Theorem 11**: Assuming `IP₂` on `M ≥ n.choose 2` bits (in particular `M = n ^ 3`) is
  `(5 / 6 + ε)`-approximated by a size-`S` circuit `C = DNF ∘ T`, `⊕Triangle` admits an
  `AM[2]-DS` protocol on arbitrary-order edge streams with `O(log n)` randomness and
  `poly(log S, 1 / ε)` proof length and verifier space, obtained by instantiating the degree-3
  `AM[6]-DS` streaming protocol from `Streaming.lean`, collapsing `AM[6]-DS` to `AM[2]-DS` via
  Babai–Moran round collapse, and reducing randomness to `O(log n)` via Newman's theorem.
-/

public section

namespace Papers.lipics_itcs_2022_67

open Cslib Cslib.BitString Cslib.Complexity Cslib.Complexity.AMGame Cslib.Streaming Finset

/-! ### Definition 10 (`⊕Triangle`) -/

/-- An undirected edge of a simple graph on `n` vertices, canonically oriented as `(u, v)` with
`u < v`. -/
abbrev EdgePair (n : ℕ) : Type :=
  {p : Fin n × Fin n // p.1 < p.2}

/-- Cardinality of `EdgePair n` is `n.choose 2`. -/
theorem card_edgePair (n : ℕ) : Fintype.card (EdgePair n) = n.choose 2 := by
  have hbij : Fintype.card (EdgePair n) =
      (Finset.powersetCard 2 (univ : Finset (Fin n))).card := by
    refine Finset.card_bij (fun e _ ↦ {e.1.1, e.1.2})
      (fun e _ ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        Finset.card_pair (ne_of_lt e.2)⟩)
      (fun e₁ _ e₂ _ heq ↦ ?_)
      (fun S hS ↦ ?_)
    · have hmem1 : e₁.1.1 ∈ ({e₂.1.1, e₂.1.2} : Finset (Fin n)) :=
        heq ▸ Finset.mem_insert_self _ _
      have hmem2 : e₁.1.2 ∈ ({e₂.1.1, e₂.1.2} : Finset (Fin n)) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
      rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
      · exact absurd (h1.trans h2.symm) (ne_of_lt e₁.2)
      · exact Subtype.ext (Prod.ext h1 h2)
      · exact absurd (lt_trans (h2 ▸ e₁.2) (h1 ▸ e₂.2)) (lt_irrefl _)
      · exact absurd (h1.trans h2.symm) (ne_of_lt e₁.2)
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS).2
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨⟨(a, b), hlt⟩, Finset.mem_univ _, rfl⟩
      · exact ⟨⟨(b, a), hgt⟩, Finset.mem_univ _, Finset.pair_comm b a⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Canonical bijection between undirected edges of `K_n` and `Fin (n.choose 2)`. -/
noncomputable def edgeEquiv (n : ℕ) : EdgePair n ≃ Fin (n.choose 2) :=
  Fintype.equivFinOfCardEq (card_edgePair n)

/-- **Definition 10 (`IsValidEdgeStream`)**: an edge stream for an undirected simple graph on `n`
vertices lists each present edge exactly once, in arbitrary order. -/
@[expose] def IsValidEdgeStream {n : ℕ} (s : List (EdgePair n)) : Prop :=
  s.Nodup

/-- Set of valid (duplicate-free, arbitrary-order) edge streams on `n` vertices. -/
@[expose] def validEdgeStreams (n : ℕ) : Set (List (EdgePair n)) :=
  {s | IsValidEdgeStream s}

/-- Edge indicator bitstring `I_e ∈ {0, 1}^{n.choose 2}` of an edge stream `s`. -/
@[expose] noncomputable def edgeIndicator {n : ℕ} (s : List (EdgePair n)) :
    BitString (n.choose 2) :=
  fun i ↦ decide ((edgeEquiv n).symm i ∈ s)

/-- **Definition 10 (`⊕Triangle` parity)**: the parity over `GF(2)` of the number of triangles
`(v < u < w)` in a graph given by its edge indicator bitstring `x : BitString (n.choose 2)`. -/
@[expose] noncomputable def triangleParity (n : ℕ) (x : BitString (n.choose 2)) : Bool :=
  ∑ t : {t : Fin n × Fin n × Fin n // t.1 < t.2.1 ∧ t.2.1 < t.2.2},
    x (edgeEquiv n ⟨(t.1.1, t.1.2.1), t.2.1⟩) *
    x (edgeEquiv n ⟨(t.1.2.1, t.1.2.2), t.2.2⟩) *
    x (edgeEquiv n ⟨(t.1.1, t.1.2.2), lt_trans t.2.1 t.2.2⟩)

/-- The `⊕Triangle` language on valid edge streams: streams whose graph has triangle parity `b`. -/
@[expose] def langTriangleParity (n : ℕ) (b : Bool) : Set (List (EdgePair n)) :=
  {s | triangleParity n (edgeIndicator s) = b}

/-- `triangleParity n` is a homogeneous degree-3 polynomial over `GF(2)` on `n.choose 2` edge
variables. -/
theorem exists_triangleParity_homog_deg3 (n : ℕ) :
    ∃ coef : (Fin 3 → Fin (n.choose 2)) → Bool,
      ∀ x : BitString (n.choose 2), evalHomogPoly coef x = triangleParity n x := by
  classical
  let Tri := {t : Fin n × Fin n × Fin n // t.1 < t.2.1 ∧ t.2.1 < t.2.2}
  let triTuple (t : Tri) : Fin 3 → Fin (n.choose 2) :=
    ![edgeEquiv n ⟨(t.1.1, t.1.2.1), t.2.1⟩,
      edgeEquiv n ⟨(t.1.2.1, t.1.2.2), t.2.2⟩,
      edgeEquiv n ⟨(t.1.1, t.1.2.2), lt_trans t.2.1 t.2.2⟩]
  have hinj : Function.Injective triTuple := by
    intro t₁ t₂ h
    have h0 : edgeEquiv n ⟨(t₁.1.1, t₁.1.2.1), t₁.2.1⟩ =
        edgeEquiv n ⟨(t₂.1.1, t₂.1.2.1), t₂.2.1⟩ := congrFun h 0
    have h1 : edgeEquiv n ⟨(t₁.1.2.1, t₁.1.2.2), t₁.2.2⟩ =
        edgeEquiv n ⟨(t₂.1.2.1, t₂.1.2.2), t₂.2.2⟩ := congrFun h 1
    have hp0 : (t₁.1.1, t₁.1.2.1) = (t₂.1.1, t₂.1.2.1) :=
      congrArg Subtype.val ((edgeEquiv n).injective h0)
    have hp1 : (t₁.1.2.1, t₁.1.2.2) = (t₂.1.2.1, t₂.1.2.2) :=
      congrArg Subtype.val ((edgeEquiv n).injective h1)
    exact Subtype.ext (Prod.ext (Prod.mk.inj hp0).1
      (Prod.ext (Prod.mk.inj hp0).2 (Prod.mk.inj hp1).2))
  let coef : (Fin 3 → Fin (n.choose 2)) → Bool := fun j ↦
    if ∃ t : Tri, triTuple t = j then true else false
  refine ⟨coef, fun x ↦ ?_⟩
  rw [evalHomogPoly_eq]
  unfold triangleParity
  have hfilt : (∑ j : Fin 3 → Fin (n.choose 2), coef j * ∏ r : Fin 3, x (j r)) =
      ∑ j ∈ univ.image triTuple, ∏ r : Fin 3, x (j r) := by
    have hset : (univ.filter fun j : Fin 3 → Fin (n.choose 2) ↦ ∃ t : Tri, triTuple t = j) =
        univ.image triTuple := by
      ext j; simp
    rw [← hset, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [coef]
    split_ifs
    · exact one_mul _
    · exact zero_mul _
  rw [hfilt, Finset.sum_image fun _ _ _ _ h ↦ hinj h]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp [triTuple, Fin.prod_univ_three, mul_assoc]

/-- Streaming algorithm computing `q` linear parities of an edge stream `s : List (EdgePair n)` in
a single pass using `q` bits of memory, independent of edge ordering. -/
noncomputable def edgeParityStreamAlg {n n' q : ℕ} (T₁ : LinearCode (n.choose 2) n')
    (idxs : Fin q → Fin n') (finish : BitString q → Bool) :
    Cslib.Streaming.Algorithm (BitString q) (EdgePair n) Bool where
  init := 0
  update st e := fun t ↦ st t + bitEquiv (T₁ (Pi.single (edgeEquiv n e) 1) (idxs t))
  output := finish

/-- On any duplicate-free edge stream `s`, `edgeParityStreamAlg` computes the exact queried bits of
`evalLinearCode T₁ (edgeIndicator s)`, regardless of edge arrival order. -/
theorem edgeParityStreamAlg_run_of_nodup {n n' q : ℕ} (T₁ : LinearCode (n.choose 2) n')
    (idxs : Fin q → Fin n') (finish : BitString q → Bool)
    {s : List (EdgePair n)} (hs : IsValidEdgeStream s) :
    (edgeParityStreamAlg T₁ idxs finish).run s =
      finish (fun t ↦ evalLinearCode T₁ (edgeIndicator s) (idxs t)) := by
  have hfold : ∀ (l : List (EdgePair n)) (st : BitString q) (t : Fin q),
      (edgeParityStreamAlg T₁ idxs finish).stateFrom st l t =
        st t + (l.map fun e ↦ bitEquiv (T₁ (Pi.single (edgeEquiv n e) 1) (idxs t))).sum := by
    intro l
    induction l with
    | nil => intro st t; simp [Algorithm.stateFrom]
    | cons a l ih =>
      intro st t
      rw [Algorithm.stateFrom_cons, ih]
      simp only [edgeParityStreamAlg, List.map_cons, List.sum_cons, add_assoc]
  change finish ((edgeParityStreamAlg T₁ idxs finish).stateFrom
    (edgeParityStreamAlg T₁ idxs finish).init s) = _
  congr 1
  funext t
  rw [hfold, evalLinearCode_apply_eq_sum]
  simp only [edgeParityStreamAlg, Pi.zero_apply, zero_add]
  rw [← List.sum_toFinset _ hs]
  have hfilter : (∑ i : Fin (n.choose 2),
      bitEquiv (T₁ (Pi.single i 1) (idxs t)) * edgeIndicator s i) =
      ∑ i ∈ univ.filter (fun i : Fin (n.choose 2) ↦ (edgeEquiv n).symm i ∈ s),
        bitEquiv (T₁ (Pi.single i 1) (idxs t)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [edgeIndicator]
    by_cases h : (edgeEquiv n).symm i ∈ s
    · rw [ite_eq_left h, decide_eq_true h]; exact mul_one _
    · rw [ite_eq_right h, decide_eq_false h]; exact mul_zero _
  rw [hfilter]
  refine Finset.sum_bij (fun e _ ↦ edgeEquiv n e)
    (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa using List.mem_toFinset.mp he⟩)
    (fun _ _ _ _ h ↦ (edgeEquiv n).injective h)
    (fun i hi ↦ ⟨(edgeEquiv n).symm i, List.mem_toFinset.mpr (Finset.mem_filter.mp hi).2, by simp⟩)
    (fun _ _ ↦ rfl)

/-! ### Theorem 11 (`AM[2]-DS` for `⊕Triangle`) -/

/-- **Theorem 11 (`AM[2]-DS` for `⊕Triangle` on arbitrary-order edge streams)**:
for any `n` and any `M ≥ n.choose 2` (in particular `M = n ^ 3`, since `n.choose 2 ≤ n ^ 3`), if
there exists a size-`S` circuit `C = DNF ∘ T` computing `IP₂` on at least a `5 / 6 + ε` fraction of
`M`-bit inputs, then for any target parity `b : Bool` there exists an `AM[2]-DS` protocol deciding
`⊕Triangle` on all duplicate-free edge streams (in arbitrary order) with:
- randomness `≤ 2 * Nat.clog 2 (n + 1) + 6` (`O(log n)`),
- proof length `≤ 2 * 10 ^ 12 * (m_round + 1) ^ 3`, where `m_round = O((log S + 1) / ε²)`,
- verifier space `≤ 2 * 10 ^ 12 * (m_round + 1) ^ 2 * (s_round + 1)`, where
  `s_round = O(log(S / ε) / ε²)`. -/
theorem theorem11_am2_ds_triangle_parity {n M n' : ℕ} (hM : n.choose 2 ≤ M)
    (C : DNFCompLinear (M + M) n') {ε : ℝ} (hε : 0 < ε)
    (happrox : C.ApproximatesIP2 (5 / 6 + ε)) (b : Bool) :
    let m_hip : ℕ := ⌈(32 / 9 : ℝ) * Real.log 180 / ε ^ 2⌉₊ + 1
    let p_hip : ℕ := m_hip * (3 * (Nat.clog 2 C.size + 1))
    let q_hip : ℕ := m_hip * (3 * Nat.clog 2 ⌈(C.size : ℝ) / (ε / 2)⌉₊)
    let m_round : ℕ := 5 * (p_hip + q_hip)
    let s_round : ℕ := 15 * q_hip
    ∃ Q : AMDS (EdgePair n),
      Q.IsAMk 2 ∧
      Q.randBits ≤ 2 * Nat.clog 2 (n + 1) + 6 ∧
      Q.proofBits ≤ 2 * 10 ^ 12 * (m_round + 1) ^ 3 ∧
      Q.spaceBits ≤ 2 * 10 ^ 12 * (m_round + 1) ^ 2 * (s_round + 1) ∧
      Q.DecidesOn (validEdgeStreams n) (langTriangleParity n b) := by
  intro m_hip p_hip q_hip m_round s_round
  -- Step 1: Obtain ground `AM[2]-HIP` for `M`-bit `L_IP` at `δ = 1 / 90`, pad down to `n.choose 2`.
  have hδ0 : (0 : ℝ) < 1 / 90 := by norm_num
  have hδ1 : (1 / 90 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨H, _hrH, hpH, hqH, hdecM⟩ := lemma5_am2hip_langIP_with_error C hε hδ0 hδ1 happrox
  have hdecE := am2hip_langIP_pad hM C.linear H hdecM
  let T_E : LinearCode (n.choose 2 + n.choose 2) n' := C.linear.comp (padPairLinearMap hM)
  have h2_90 : (2 : ℝ) / (1 / 90 : ℝ) = 180 := by norm_num
  rw [h2_90] at hpH hqH
  -- Step 2: Build the `AM[6]-DS` protocol on `EdgePair n` with `k = 5` (`2^5 = 32 ≥ 18 = 6 * 3`).
  obtain ⟨coef, hcoef⟩ := exists_triangleParity_homog_deg3 n
  let q := H.queryCount
  let M_cl := max 1 (5 * q)
  let aLen := 5 * M_cl + 5 * H.randBits
  let mLen := 5 * (H.proofBits + q)
  let P₆ : AMDS (EdgePair n) :=
    { shape := multiRoundShape aLen mLen 3
      spaceBits := 3 * (5 * q)
      streamAlg := fun τ ↦
        let res := homogAMDSQuery T_E H 5 coef b τ
        edgeParityStreamAlg (leftLinearCode T_E) res.1 res.2 }
  have hP₆_shape : P₆.shape =
      [(.arthur, aLen), (.merlin, mLen), (.arthur, aLen), (.merlin, mLen),
       (.arthur, aLen), (.merlin, mLen)] := rfl
  have hP₆_run (τ : List Bool) {s : List (EdgePair n)} (hs : IsValidEdgeStream s) :
      (P₆.streamAlg τ).run s =
        let res := homogAMDSQuery T_E H 5 coef b τ
        res.2 (fun t ↦ evalLinearCode (leftLinearCode T_E) (edgeIndicator s) (res.1 t)) :=
    edgeParityStreamAlg_run_of_nodup (leftLinearCode T_E) _ _ hs
  have hP₆_decides : P₆.DecidesOn (validEdgeStreams n) (langTriangleParity n b) := by
    have h90 : ((1 / (6 * ((3 : ℕ) : ℚ) * ((5 : ℕ) : ℚ)) : ℚ) : ℝ) = 1 / 90 := by norm_num
    have hdec_bits := homogAMDS_decidesBits (d := 3) (by norm_num) T_E H (k := 5)
      (by norm_num) (by norm_num) (by rw [h90]; exact hdecE) coef b
    intro s hs
    have hacc_eq : P₆.acceptProb s =
        (homogAMDS T_E H 5 coef b).acceptProb (graphStream (edgeIndicator s)) := by
      rw [AMDS.acceptProb_eq, AMDS.acceptProb_eq, homogAMDS_shape]
      refine congrArg (value true (multiRoundShape aLen mLen 3)) (funext fun τ ↦ ?_)
      rw [hP₆_run τ hs, homogAMDS_streamAlg_run]
    rw [hacc_eq]
    have hmem_iff : s ∈ langTriangleParity n b ↔
        edgeIndicator s ∈ {x : BitString (n.choose 2) | evalHomogPoly coef x = b} := by
      simp only [langTriangleParity, Set.mem_ofPred_eq, hcoef]
    have hspec := hdec_bits (edgeIndicator s)
    exact ⟨fun hm ↦ hspec.1 (hmem_iff.mp hm), fun hnm ↦ hspec.2 (fun hm ↦ hnm (hmem_iff.mpr hm))⟩
  -- Step 3: Collapse `AM[6]-DS` to `AM[2]-DS` via `AMDS.collapseAM6ToAM2`.
  obtain ⟨P₂, ⟨A₂, M₂, hP₂_shape⟩, _hP₂_am2, hP₂_dec, hP₂_cong, hP₂_proof, hP₂_space⟩ :=
    P₆.collapseAM6ToAM2 hP₆_shape hP₆_decides
  -- Step 4: Reduce randomness to `O(log n)` via `AMDS.newman_reduce_AM2` using `edgeIndicator`.
  let r : ℕ := Nat.clog 2 (18 * (n.choose 2 + 1))
  have hr_cond : (Fintype.card (BitString (n.choose 2)) : ℝ) *
      Real.exp (-2 * (1 / 6 : ℝ) ^ 2 * (2 ^ r : ℝ)) < 1 := by
    have hcard : (Fintype.card (BitString (n.choose 2)) : ℝ) = (2 ^ (n.choose 2) : ℝ) := by simp
    rw [hcard]
    refine two_pow_mul_exp_lt_one (by norm_num) ?_
    have hrew : ((n.choose 2 + 1 : ℕ) : ℝ) / (2 * (1 / 6 : ℝ) ^ 2) =
        ((18 * (n.choose 2 + 1) : ℕ) : ℝ) := by
      push_cast; ring
    rw [hrew]
    exact_mod_cast Nat.le_pow_clog one_lt_two (18 * (n.choose 2 + 1))
  have hinv : ∀ s₁ ∈ validEdgeStreams n, ∀ s₂ ∈ validEdgeStreams n,
      edgeIndicator s₁ = edgeIndicator s₂ →
      (s₁ ∈ langTriangleParity n b ↔ s₂ ∈ langTriangleParity n b) ∧
      ∀ τ, (P₂.streamAlg τ).run s₁ = (P₂.streamAlg τ).run s₂ := by
    intro s₁ hs₁ s₂ hs₂ hind
    refine ⟨by simp [langTriangleParity, hind], fun τ ↦ hP₂_cong τ s₁ s₂ fun τ' ↦ ?_⟩
    rw [hP₆_run τ' hs₁, hP₆_run τ' hs₂, hind]
  obtain ⟨Q, hQ_am2, hQ_rand, hQ_proof, hQ_space, hQ_dec⟩ :=
    P₂.newman_reduce_AM2 hP₂_shape hP₂_dec edgeIndicator hinv hr_cond
  -- Step 5: Verify the explicit complexity bounds.
  have hr_le : Q.randBits ≤ 2 * Nat.clog 2 (n + 1) + 6 := by
    rw [hQ_rand]
    have hchoose : n.choose 2 ≤ n * n := by
      have h1 := Nat.choose_two_right n
      rw [h1]
      exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
    have hle64 : 18 * (n.choose 2 + 1) ≤ 64 * ((n + 1) * (n + 1)) := by nlinarith
    have hpow : 18 * (n.choose 2 + 1) ≤ 2 ^ (2 * Nat.clog 2 (n + 1) + 6) := by
      have hclog := Nat.le_pow_clog one_lt_two (n + 1)
      have hsq : (n + 1) * (n + 1) ≤ 2 ^ (2 * Nat.clog 2 (n + 1)) := by
        rw [two_mul, pow_add]
        exact Nat.mul_le_mul hclog hclog
      calc 18 * (n.choose 2 + 1) ≤ 64 * ((n + 1) * (n + 1)) := hle64
        _ ≤ 64 * 2 ^ (2 * Nat.clog 2 (n + 1)) := Nat.mul_le_mul_left 64 hsq
        _ = 2 ^ (2 * Nat.clog 2 (n + 1) + 6) := by rw [pow_add]; norm_num; ring
    exact (Nat.clog_le_iff_le_pow one_lt_two).mpr hpow
  have hmLen_le : mLen ≤ m_round := by
    dsimp only [mLen, m_round, q]
    gcongr
  have hsp6_le : P₆.spaceBits ≤ s_round := by
    change 3 * (5 * H.queryCount) ≤ 15 * q_hip
    have : H.queryCount ≤ q_hip := hqH
    omega
  have hM₂_eq : M₂ = P₂.proofBits := by
    rw [AMDS.proofBits_eq, hP₂_shape, merlinBits_cons_arthur, merlinBits_cons_merlin,
      merlinBits_nil, Nat.add_zero]
  have h48 : 48 * (4 * 10 ^ 10) ≤ 2 * 10 ^ 12 := by norm_num
  refine ⟨Q, hQ_am2, hr_le, ?_, ?_, hQ_dec⟩
  · rw [hQ_proof, hM₂_eq]
    calc 48 * P₂.proofBits
        ≤ 48 * (4 * 10 ^ 10 * (mLen + 1) * (mLen + 1) * (mLen + 1)) :=
          Nat.mul_le_mul_left 48 hP₂_proof
      _ ≤ 48 * (4 * 10 ^ 10 * (m_round + 1) * (m_round + 1) * (m_round + 1)) := by gcongr
      _ = (48 * (4 * 10 ^ 10)) * (m_round + 1) ^ 3 := by ring
      _ ≤ 2 * 10 ^ 12 * (m_round + 1) ^ 3 := Nat.mul_le_mul_right _ h48
  · rw [hQ_space]
    calc 48 * P₂.spaceBits
        ≤ 48 * (4 * 10 ^ 10 * (mLen + 1) * (mLen + 1) * (P₆.spaceBits + 1)) :=
          Nat.mul_le_mul_left 48 hP₂_space
      _ ≤ 48 * (4 * 10 ^ 10 * (m_round + 1) * (m_round + 1) * (s_round + 1)) := by gcongr
      _ = (48 * (4 * 10 ^ 10)) * ((m_round + 1) ^ 2 * (s_round + 1)) := by ring
      _ ≤ (2 * 10 ^ 12) * ((m_round + 1) ^ 2 * (s_round + 1)) := Nat.mul_le_mul_right _ h48
      _ = 2 * 10 ^ 12 * (m_round + 1) ^ 2 * (s_round + 1) := by ring

end Papers.lipics_itcs_2022_67
