module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Hitendra Kumar, Soumen
   Maity, Saket Saurabh, Shuvam Kant Tripathi, "Maximum Minimal Feedback Vertex Set: A
   Parameterized Perspective", arXiv:2208.01953, https://arxiv.org/abs/2208.01953. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.FineGrained.FunctionRates
public import CslibFrontier.Computability.Complexity.Parameterized
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2208_01953.Defs
public import Papers.arxiv_2208_01953.GraphPolyTime
public import Papers.arxiv_2208_01953.Section3_VertexCoverChecker

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatPower
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2208_01953.Section3_VertexCoverCompleteness
import Papers.arxiv_2208_01953.Section3_VertexCoverSoundness

/-!
# Section 3: FPT Algorithm Parameterized by Vertex Cover Number (Theorem 2)

Formalizes **Theorem 2** (`thmintro:mmfvsvc`, `main.tex:207-210, 577-851`) of `arXiv:2208.01953`
unconditionally under standard Lean axioms: **Max Min FVS** is solvable in time
$2^{O(\mathsf{vc}(G) \log(\mathsf{vc}(G) + 2))} (|\mathrm{enc}(x)| + 1)^c$, and in particular
belongs to $\mathsf{FPT}$ parameterized by the vertex cover number $\mathsf{vc}(G)$.

Also provides concrete non-degenerate joint witnesses on `figure1EncodedGraph` (the `Graph` encoding
of Figure 1 from `main.tex:207-239`) establishing `vc = 2`, `opt = 4`, positive/negative membership
in `MaxMinFVS`, and agreement with `decideMaxMinFVSVC`.

## Main definitions

* `Papers.arxiv_2208_01953.decideMaxMinFVSVC`: single-loop FPT decision procedure for
  **Max Min FVS** parameterized by vertex cover number.
* `Papers.arxiv_2208_01953.figure1EncodedGraph`: `Graph`-encoded Figure 1 witness graph.

## Main results

* `Papers.arxiv_2208_01953.decideMaxMinFVSVC_eq_true_iff`: exact decision correctness.
* `Papers.arxiv_2208_01953.theorem_2_mmfvs_vc_fpt`: Theorem 2 (`2^{O(vc log(vc+2))} poly(|x|)`).
* `Papers.arxiv_2208_01953.theorem_2_MaxMinFVS_mem_FPT_vc`: `MaxMinFVS ∈ FPT` w.r.t. `vc(G)`.
* `Papers.arxiv_2208_01953.figure1EncodedGraph_witness`: joint non-degenerate witnesses.
-/

public section

namespace Papers.arxiv_2208_01953

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Executable single-loop FPT decision procedure -/

section FPTAlgorithm

private abbrev VCSearchState : Type := (((Graph × List ℕ) × ℕ) × ℕ) × Bool

private abbrev encVCIn : (Graph × List ℕ) × ℕ ↪ List Bool :=
  encPair (encPair encGraph (encList encNat)) encNat

private abbrev encVCSearchState : VCSearchState ↪ List Bool :=
  encPair (encPair encVCIn encNat) encBool

private def vcSearchStep (s : VCSearchState) : VCSearchState :=
  ((s.1.1, s.1.2 + 1), s.2 || vcCheckMask s.1.1.1.1 s.1.1.1.2 s.1.1.2 s.1.2)

/-- Given `(G, C, k)`, enumerate all `mask < 2 ^ vcTotalBits |C|` and test `vcCheckMask`. -/
def decideGivenVC (p : (Graph × List ℕ) × ℕ) : Bool :=
  (vcSearchStep^[2 ^ vcTotalBits p.1.2.length] ((p, 0), false)).2

/-- Executable FPT decision algorithm for **Max Min FVS** parameterized by vertex cover number. -/
def decideMaxMinFVSVC (x : MaxMinFVSInstance) : Bool :=
  decideGivenVC ((x.graph, findMinVertexCover x.graph), x.k)

private lemma vcSearchStep_iter (p : (Graph × List ℕ) × ℕ) (m : ℕ) :
    (vcSearchStep^[m] ((p, 0), false)).1 = (p, m) ∧
    ((vcSearchStep^[m] ((p, 0), false)).2 = true ↔
      ∃ mask < m, vcCheckMask p.1.1 p.1.2 p.2 mask = true) := by
  induction m with
  | zero =>
    refine ⟨rfl, ?_⟩
    simp
  | succ m ih =>
    obtain ⟨hfst, hiff⟩ := ih
    rw [Function.iterate_succ_apply']
    set st := vcSearchStep^[m] ((p, 0), false)
    have hstep1 : (vcSearchStep st).1 = (p, m + 1) := by
      simp [vcSearchStep, hfst]
    have hstep2 : (vcSearchStep st).2 = (st.2 || vcCheckMask p.1.1 p.1.2 p.2 m) := by
      simp [vcSearchStep, hfst]
    refine ⟨hstep1, ?_⟩
    rw [hstep2, Bool.or_eq_true, hiff]
    constructor
    · rintro (⟨mask, hlt, hok⟩ | hok)
      · exact ⟨mask, Nat.lt_succ_of_lt hlt, hok⟩
      · exact ⟨m, Nat.lt_succ_self m, hok⟩
    · rintro ⟨mask, hlt, hok⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | rfl
      · exact Or.inl ⟨mask, hlt', hok⟩
      · exact Or.inr hok

/-- Exact decision correctness of `decideMaxMinFVSVC`. -/
theorem decideMaxMinFVSVC_eq_true_iff (x : MaxMinFVSInstance) :
    decideMaxMinFVSVC x = true ↔ x ∈ MaxMinFVS := by
  unfold decideMaxMinFVSVC decideGivenVC
  obtain ⟨hC_nd, hCV, hC_vc, _⟩ := findMinVertexCover_spec x.graph
  rw [(vcSearchStep_iter ((x.graph, findMinVertexCover x.graph), x.k) _).2]
  constructor
  · rintro ⟨mask, _, hchk⟩
    exact vcCheckMask_sound hC_nd hCV hC_vc hchk
  · intro hx
    exact vcCheckMask_complete hC_nd hCV hC_vc hx

end FPTAlgorithm

/-! ### Running time analysis and Theorem 2 (`thmintro:mmfvsvc`) -/

section Theorem2Proof

private theorem computableInPolyTime_vcSearchStep :
    ComputableInPolyTime vcSearchStep encVCSearchState encVCSearchState := by
  unfold vcSearchStep
  have h1 : ComputableInPolyTime (fun s : VCSearchState => (s.1.1, s.1.2 + 1))
      encVCSearchState (encPair encVCIn encNat) :=
    ((fst encVCIn encNat).comp (fst _ _)).prod
      (binary_add' ((snd encVCIn encNat).comp (fst _ _)) (const 1))
  have hchk : ComputableInPolyTime
      (fun s : VCSearchState => vcCheckMask s.1.1.1.1 s.1.1.1.2 s.1.1.2 s.1.2)
      encVCSearchState encBool :=
    computableInPolyTime_vcCheckMask.comp (fst (encPair encVCIn encNat) encBool)
  have h2 : ComputableInPolyTime
      (fun s : VCSearchState => s.2 || vcCheckMask s.1.1.1.1 s.1.1.1.2 s.1.1.2 s.1.2)
      encVCSearchState encBool :=
    bool_or' (snd (encPair encVCIn encNat) encBool) hchk
  exact (h1.prod h2).of_enc_eq fun _ => rfl

private theorem computableInO_decideGivenVC :
    ∃ d : ℕ, ComputableInO decideGivenVC encVCIn encBool
      (fun p => 2 ^ vcTotalBits p.1.2.length * ((encVCIn p).length + 1) ^ d)
      (fun p => 2 ^ vcTotalBits p.1.2.length * ((encVCIn p).length + 1) ^ d) := by
  obtain ⟨ds, _, hstep⟩ := computableInPolyTime_vcSearchStep.exists_degree
  obtain ⟨dn, _, hn⟩ := (show ComputableInPolyTime
    (fun p : (Graph × List ℕ) × ℕ => 2 ^ vcTotalBits p.1.2.length) encVCIn encNat by
      have hClen : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => p.1.2.length)
          encVCIn encUnary := (length_list encNat).comp ((snd encGraph (encList encNat)).comp
          (fst _ _))
      exact binary_two_pow.comp (computableInPolyTime_vcTotalBits.comp hClen)).exists_degree
  obtain ⟨di, _, hi⟩ := (show ComputableInPolyTime
    (fun p : (Graph × List ℕ) × ℕ => ((p, 0), false)) encVCIn encVCSearchState by
      exact (id'.prod (const 0)).prod (const false)).exists_degree
  obtain ⟨da, _, ha⟩ := (show ComputableInPolyTime (fun s : VCSearchState => s.2)
    encVCSearchState encBool by fun_prop).exists_degree
  let B : (Graph × List ℕ) × ℕ → ℕ := fun p =>
    2 * (2 * (encVCIn p).length + (vcTotalBits p.1.2.length + 1) + 2) + 3
  have hstate : ∀ p (k : ℕ), k ≤ 2 ^ vcTotalBits p.1.2.length →
      (encVCSearchState (vcSearchStep^[k] ((p, 0), false))).length ≤ B p := by
    intro p k hk
    have hfst := (vcSearchStep_iter p k).1
    have hk_len : (encNat k).length ≤ vcTotalBits p.1.2.length + 1 :=
      (length_encNat_mono hk).trans_eq (length_encNat_two_pow _)
    have hb_len : (encBool (vcSearchStep^[k] ((p, 0), false)).2).length = 1 := by
      cases (vcSearchStep^[k] ((p, 0), false)).2 <;> rfl
    rw [encVCSearchState, length_encPair, hfst, length_encPair, hb_len]
    dsimp only [B]
    omega
  have hround : ∀ p (k : ℕ), k ≤ 2 ^ vcTotalBits p.1.2.length →
      ((encVCSearchState (vcSearchStep^[k] ((p, 0), false))).length + 1) ^ ds ≤
        (B p + 1) ^ ds := fun p k hk =>
    Nat.pow_le_pow_left (Nat.add_le_add_right (hstate p k hk) 1) ds
  have hit := ha.inO.comp (ComputableInO.iterate hn.inO hi.inO hstep.inO hround hround hstate)
  have hBitsPoly : PolyBounded (fun p : (Graph × List ℕ) × ℕ => (encVCIn p).length)
      (fun p => vcTotalBits p.1.2.length) :=
    (computableInPolyTime_vcTotalBits.comp
      ((length_list encNat).comp ((snd encGraph (encList encNat)).comp (fst _ _)))).polyBounded
  have hBpoly : PolyBounded (fun p : (Graph × List ℕ) × ℕ => (encVCIn p).length) B := by
    dsimp only [B]; growth_poly
  have hpoly : PolyBounded (fun p : (Graph × List ℕ) × ℕ => (encVCIn p).length)
      (fun p => ((encVCIn p).length + 1) ^ dn + ((encVCIn p).length + 1) ^ di +
        (B p + 1) ^ da +
        2 * ((B p + 1) ^ ds + B p + (vcTotalBits p.1.2.length + 2) ^ 2)) := by
    growth_poly
  obtain ⟨Cp, E, hCp⟩ := hpoly.exists_le
  refine ⟨E, (hit.of_enc_eq (g := decideGivenVC) (encC := encBool) fun _ => rfl).mono
    (Cp + 1) (fun p => ?_) (fun p => ?_)⟩
  · have hP := hCp p
    have hst_end := hstate p (2 ^ vcTotalBits p.1.2.length) le_rfl
    have ha_end : ((encVCSearchState (vcSearchStep^[2 ^ vcTotalBits p.1.2.length]
        ((p, 0), false))).length + 1) ^ da ≤ (B p + 1) ^ da :=
      Nat.pow_le_pow_left (Nat.add_le_add_right hst_end 1) da
    have hlen_n : (encNat (2 ^ vcTotalBits p.1.2.length)).length + 1 ≤
        vcTotalBits p.1.2.length + 2 := by rw [length_encNat_two_pow]
    have hsq : ((encNat (2 ^ vcTotalBits p.1.2.length)).length + 1) ^ 2 ≤
        (vcTotalBits p.1.2.length + 2) ^ 2 := Nat.pow_le_pow_left hlen_n 2
    have h2pos : 1 ≤ 2 ^ vcTotalBits p.1.2.length := Nat.one_le_two_pow
    have hstep_cnt : 2 ^ vcTotalBits p.1.2.length + 1 ≤ 2 * 2 ^ vcTotalBits p.1.2.length := by
      omega
    have h1 : ((encVCIn p).length + 1) ^ dn + ((encVCIn p).length + 1) ^ di +
        ((encVCSearchState (vcSearchStep^[2 ^ vcTotalBits p.1.2.length]
          ((p, 0), false))).length + 1) ^ da ≤
        2 ^ vcTotalBits p.1.2.length *
          (((encVCIn p).length + 1) ^ dn + ((encVCIn p).length + 1) ^ di + (B p + 1) ^ da) :=
      (by omega : _ ≤ _).trans (Nat.le_mul_of_pos_left _ h2pos)
    have h2 : (2 ^ vcTotalBits p.1.2.length + 1) *
        ((B p + 1) ^ ds + B p + ((encNat (2 ^ vcTotalBits p.1.2.length)).length + 1) ^ 2) ≤
        2 ^ vcTotalBits p.1.2.length *
          (2 * ((B p + 1) ^ ds + B p + (vcTotalBits p.1.2.length + 2) ^ 2)) := by
      exact (Nat.mul_le_mul hstep_cnt (Nat.add_le_add_left hsq _)).trans_eq (by ring)
    have hcomb := Nat.add_le_add h1 h2
    rw [← Nat.mul_add] at hcomb
    have hbound : ((encVCIn p).length + 1) ^ dn + ((encVCIn p).length + 1) ^ di +
        (2 ^ vcTotalBits p.1.2.length + 1) *
          ((B p + 1) ^ ds + B p + ((encNat (2 ^ vcTotalBits p.1.2.length)).length + 1) ^ 2) +
        ((encVCSearchState (vcSearchStep^[2 ^ vcTotalBits p.1.2.length]
          ((p, 0), false))).length + 1) ^ da ≤
        Cp * (2 ^ vcTotalBits p.1.2.length * ((encVCIn p).length + 1) ^ E) := by
      have hrearr : ((encVCIn p).length + 1) ^ dn + ((encVCIn p).length + 1) ^ di +
          (2 ^ vcTotalBits p.1.2.length + 1) *
            ((B p + 1) ^ ds + B p + ((encNat (2 ^ vcTotalBits p.1.2.length)).length + 1) ^ 2) +
          ((encVCSearchState (vcSearchStep^[2 ^ vcTotalBits p.1.2.length]
            ((p, 0), false))).length + 1) ^ da =
          ((encVCIn p).length + 1) ^ dn + ((encVCIn p).length + 1) ^ di +
          ((encVCSearchState (vcSearchStep^[2 ^ vcTotalBits p.1.2.length]
            ((p, 0), false))).length + 1) ^ da +
          (2 ^ vcTotalBits p.1.2.length + 1) *
            ((B p + 1) ^ ds + B p + ((encNat (2 ^ vcTotalBits p.1.2.length)).length + 1) ^ 2) :=
        by omega
      rw [hrearr]
      exact (hcomb.trans (Nat.mul_le_mul_left _ hP)).trans_eq (by ring)
    exact hbound.trans
      ((Nat.mul_le_mul_right _ (Nat.le_succ Cp)).trans (Nat.mul_le_mul_left _ (Nat.le_succ _)))
  · have hP := hCp p
    have hst_end := hstate p (2 ^ vcTotalBits p.1.2.length) le_rfl
    have ha_end : ((encVCSearchState (vcSearchStep^[2 ^ vcTotalBits p.1.2.length]
        ((p, 0), false))).length + 1) ^ da ≤ (B p + 1) ^ da :=
      Nat.pow_le_pow_left (Nat.add_le_add_right hst_end 1) da
    have hlen_n : (encNat (2 ^ vcTotalBits p.1.2.length)).length ≤
        (vcTotalBits p.1.2.length + 2) ^ 2 := by
      rw [length_encNat_two_pow]; nlinarith
    have h2pos : 1 ≤ 2 ^ vcTotalBits p.1.2.length := Nat.one_le_two_pow
    have hsp : ((encVCIn p).length + 1) ^ dn + ((encVCIn p).length + 1) ^ di +
        (B p + 1) ^ ds + B p + (encNat (2 ^ vcTotalBits p.1.2.length)).length +
        ((encVCSearchState (vcSearchStep^[2 ^ vcTotalBits p.1.2.length]
          ((p, 0), false))).length + 1) ^ da ≤
        ((encVCIn p).length + 1) ^ dn + ((encVCIn p).length + 1) ^ di + (B p + 1) ^ da +
          2 * ((B p + 1) ^ ds + B p + (vcTotalBits p.1.2.length + 2) ^ 2) := by omega
    have hbound : ((encVCIn p).length + 1) ^ dn + ((encVCIn p).length + 1) ^ di +
        (B p + 1) ^ ds + B p + (encNat (2 ^ vcTotalBits p.1.2.length)).length +
        ((encVCSearchState (vcSearchStep^[2 ^ vcTotalBits p.1.2.length]
          ((p, 0), false))).length + 1) ^ da ≤
        Cp * (2 ^ vcTotalBits p.1.2.length * ((encVCIn p).length + 1) ^ E) := by
      calc _ ≤ Cp * ((encVCIn p).length + 1) ^ E := hsp.trans hP
        _ ≤ 2 ^ vcTotalBits p.1.2.length * (Cp * ((encVCIn p).length + 1) ^ E) :=
            Nat.le_mul_of_pos_left _ h2pos
        _ = Cp * (2 ^ vcTotalBits p.1.2.length * ((encVCIn p).length + 1) ^ E) := by ring
    exact hbound.trans
      ((Nat.mul_le_mul_right _ (Nat.le_succ Cp)).trans (Nat.mul_le_mul_left _ (Nat.le_succ _)))

/-- Exact runtime certificate for `decideMaxMinFVSVC`: runs in time
`O(2 ^ vcTotalBits (vc(G)) * (|enc(x)| + 1) ^ c)`. -/
theorem computableInTimeO_decideMaxMinFVSVC :
    ∃ c : ℕ, ComputableInTimeO decideMaxMinFVSVC encMaxMinFVS encBool
      (fun x => (2 : ℝ) ^ (vcTotalBits x.graph.vertexCoverNum : ℝ) *
        ((encMaxMinFVS x).length + 1) ^ c) := by
  obtain ⟨E, hvc_time⟩ := computableInTimeO_findMinVertexCover
  obtain ⟨t_vc, C_vc, hvc_inO, hvc_bound⟩ := hvc_time.exists_computableInO
  obtain ⟨df, hf_inO⟩ := computableInO_decideGivenVC
  have hG_pt : ComputableInPolyTime (fun x : MaxMinFVSInstance => x.graph) encMaxMinFVS encGraph :=
    by fun_prop
  have hk_pt : ComputableInPolyTime (fun x : MaxMinFVSInstance => x.k) encMaxMinFVS encNat :=
    by fun_prop
  obtain ⟨dg, _, hg_deg⟩ := hG_pt.exists_degree
  obtain ⟨dk, _, hk_deg⟩ := hk_pt.exists_degree
  obtain ⟨Cv, Dv, hv_poly⟩ :=
    ((length_list encNat).comp Graph.computableInPolyTime_distinctVertices).polyBounded.exists_le
  let c : ℕ := max (max (max E dg) dk) ((Dv + 1) * df)
  refine ⟨c, ?_⟩
  have hvc_comp := hvc_inO.comp hg_deg.inO
  have hprep : ComputableInO
      (fun x : MaxMinFVSInstance => ((x.graph, findMinVertexCover x.graph), x.k))
      encMaxMinFVS encVCIn
      (fun x => ((encMaxMinFVS x).length + 1) ^ dg +
        (((encMaxMinFVS x).length + 1) ^ dg + t_vc x.graph) +
        ((encMaxMinFVS x).length + 1) ^ dk)
      (fun x => ((encMaxMinFVS x).length + 1) ^ dg +
        (((encMaxMinFVS x).length + 1) ^ dg + t_vc x.graph) +
        ((encMaxMinFVS x).length + 1) ^ dk) :=
    (hg_deg.inO.prod hvc_comp).prod hk_deg.inO
  have hcomp := hf_inO.comp hprep
  let K : ℕ := 4 * Cv + 12
  let Mtot : ℕ := 3 + 2 * C_vc + K ^ df
  refine (ComputableInTimeO.of_computableInO (f := decideMaxMinFVSVC)
    (T := fun x => (Mtot : ℝ) * ((2 : ℝ) ^ (vcTotalBits x.graph.vertexCoverNum : ℝ) *
      ((encMaxMinFVS x).length + 1) ^ c)) hcomp fun x => ?_).mono Mtot
    (fun _ => le_add_of_nonneg_right (Nat.cast_nonneg _)) (fun _ => by positivity)
  set G := x.graph
  set C := findMinVertexCover G
  obtain ⟨_, hCV, _, hClen⟩ := findMinVertexCover_spec G
  change C.length = G.vertexCoverNum at hClen
  have hG_le_x : (encGraph G).length ≤ (encMaxMinFVS x).length := by
    rw [encMaxMinFVS_apply, length_encPair]; dsimp only [G]; omega
  have hk_le_x : (encNat x.k).length ≤ (encMaxMinFVS x).length := by
    rw [encMaxMinFVS_apply, length_encPair]; dsimp only; omega
  have hvc_le_V : G.vertexCoverNum ≤ G.distinctVertices.length := by
    have hmem := Graph.vertexCoverNum_mem_VertexCover G
    have hle := (mem_VertexCover_iff_exists_card_le.mp hmem).1
    rwa [← Graph.length_distinctVertices] at hle
  have hClen_enc : (encList encNat C).length ≤
      (2 * (encGraph G).length + 2) * G.distinctVertices.length := by
    have hstep : ∀ l : List ℕ, (∀ v ∈ l, v ∈ G.vertices) →
        (encList encNat l).length ≤ (2 * (encGraph G).length + 2) * l.length := by
      intro l
      induction l with
      | nil => intro _; simp [encList_nil]
      | cons a as ih =>
        intro hmem
        have ha : (encNat a).length ≤ (encGraph G).length := by
          calc (encNat a).length ≤ (encList encNat G.vertices).length :=
                length_le_encList_of_mem encNat (hmem a List.mem_cons_self)
            _ ≤ (encGraph G).length := by rw [encGraph_apply, length_encPair]; dsimp only; omega
        have htail := ih (fun v hv => hmem v (List.mem_cons_of_mem a hv))
        simp only [encList_cons, List.length_append, length_frame, List.length_cons]
        nlinarith
    exact (hstep C hCV).trans (Nat.mul_le_mul_left _ (by omega))
  have hV_le : G.distinctVertices.length ≤ Cv * ((encMaxMinFVS x).length + 1) ^ Dv :=
    (hv_poly G).trans (Nat.mul_le_mul_left Cv (Nat.pow_le_pow_left (by omega) Dv))
  have hCenc_poly : (encList encNat C).length ≤
      2 * Cv * ((encMaxMinFVS x).length + 1) ^ (Dv + 1) := by
    calc (encList encNat C).length
        ≤ 2 * ((encMaxMinFVS x).length + 1) * G.distinctVertices.length := by nlinarith
      _ ≤ 2 * ((encMaxMinFVS x).length + 1) * (Cv * ((encMaxMinFVS x).length + 1) ^ Dv) :=
          Nat.mul_le_mul_left _ hV_le
      _ = 2 * Cv * ((encMaxMinFVS x).length + 1) ^ (Dv + 1) := by rw [pow_succ']; ring
  have hposDv1 : 1 ≤ ((encMaxMinFVS x).length + 1) ^ (Dv + 1) :=
    Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hlin_Dv1 : (encMaxMinFVS x).length + 1 ≤ ((encMaxMinFVS x).length + 1) ^ (Dv + 1) := by
    calc (encMaxMinFVS x).length + 1 = ((encMaxMinFVS x).length + 1) ^ 1 := (pow_one _).symm
      _ ≤ ((encMaxMinFVS x).length + 1) ^ (Dv + 1) :=
          Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.succ_le_succ (Nat.zero_le Dv))
  have hIn_len : (encVCIn ((G, C), x.k)).length + 1 ≤
      K * ((encMaxMinFVS x).length + 1) ^ (Dv + 1) := by
    rw [encVCIn, length_encPair, length_encPair]
    dsimp only [K]
    nlinarith
  have hIn_pow : ((encVCIn ((G, C), x.k)).length + 1) ^ df ≤
      K ^ df * ((encMaxMinFVS x).length + 1) ^ c := by
    calc ((encVCIn ((G, C), x.k)).length + 1) ^ df
        ≤ (K * ((encMaxMinFVS x).length + 1) ^ (Dv + 1)) ^ df := Nat.pow_le_pow_left hIn_len df
      _ = K ^ df * (((encMaxMinFVS x).length + 1) ^ (Dv + 1)) ^ df := Nat.mul_pow _ _ df
      _ = K ^ df * ((encMaxMinFVS x).length + 1) ^ ((Dv + 1) * df) := by rw [← pow_mul]
      _ ≤ K ^ df * ((encMaxMinFVS x).length + 1) ^ c :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _))
  have ht_vc_nat : t_vc G ≤
      C_vc * (2 ^ G.vertexCoverNum * ((encGraph G).length + 1) ^ E) + C_vc := by
    have hr := hvc_bound G
    rw [Real.rpow_natCast] at hr
    exact_mod_cast hr
  have hvc_le_bits : G.vertexCoverNum ≤ vcTotalBits G.vertexCoverNum :=
    le_vcTotalBits G.vertexCoverNum
  have h2vc_le : 2 ^ G.vertexCoverNum ≤ 2 ^ vcTotalBits G.vertexCoverNum :=
    Nat.pow_le_pow_right (by norm_num) hvc_le_bits
  have hpowE : ((encGraph G).length + 1) ^ E ≤ ((encMaxMinFVS x).length + 1) ^ c :=
    (Nat.pow_le_pow_left (by omega) E).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _)
        (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)))
  have hpowDg : ((encMaxMinFVS x).length + 1) ^ dg ≤ ((encMaxMinFVS x).length + 1) ^ c :=
    Nat.pow_le_pow_right (Nat.succ_pos _)
      (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _))
  have hpowDk : ((encMaxMinFVS x).length + 1) ^ dk ≤ ((encMaxMinFVS x).length + 1) ^ c :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_right _ _) (le_max_left _ _))
  set B := 2 ^ vcTotalBits G.vertexCoverNum * ((encMaxMinFVS x).length + 1) ^ c
  have hB_pos : 1 ≤ B :=
    Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (Nat.succ_pos _))
  have h2pos : 1 ≤ 2 ^ vcTotalBits G.vertexCoverNum := Nat.one_le_two_pow
  have hterm_dg : ((encMaxMinFVS x).length + 1) ^ dg ≤ B :=
    hpowDg.trans (Nat.le_mul_of_pos_left _ h2pos)
  have hterm_dk : ((encMaxMinFVS x).length + 1) ^ dk ≤ B :=
    hpowDk.trans (Nat.le_mul_of_pos_left _ h2pos)
  have hterm_vc : t_vc G ≤ (2 * C_vc) * B := by
    have hmul1 : 2 ^ G.vertexCoverNum * ((encGraph G).length + 1) ^ E ≤ B :=
      Nat.mul_le_mul h2vc_le hpowE
    calc t_vc G ≤ C_vc * B + C_vc :=
          ht_vc_nat.trans (Nat.add_le_add_right (Nat.mul_le_mul_left C_vc hmul1) C_vc)
      _ ≤ C_vc * B + C_vc * B := Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hB_pos) _
      _ = (2 * C_vc) * B := by ring
  have hterm_f : 2 ^ vcTotalBits C.length * ((encVCIn ((G, C), x.k)).length + 1) ^ df ≤
      K ^ df * B := by
    rw [hClen]
    exact (Nat.mul_le_mul_left (2 ^ vcTotalBits G.vertexCoverNum) hIn_pow).trans_eq
      (by dsimp only [B]; ring)
  have hnat_tot :
      ((encMaxMinFVS x).length + 1) ^ dg +
        (((encMaxMinFVS x).length + 1) ^ dg + t_vc G) +
        ((encMaxMinFVS x).length + 1) ^ dk +
        2 ^ vcTotalBits C.length * ((encVCIn ((G, C), x.k)).length + 1) ^ df ≤ Mtot * B := by
    have hsum : Mtot * B = B + B + B + (2 * C_vc) * B + K ^ df * B := by dsimp only [Mtot]; ring
    rw [hsum]
    omega
  have hcast : ((Mtot * B : ℕ) : ℝ) =
      (Mtot : ℝ) * ((2 : ℝ) ^ (vcTotalBits G.vertexCoverNum : ℝ) *
        ((encMaxMinFVS x).length + 1) ^ c) := by
    dsimp only [B]
    rw [Real.rpow_natCast]
    push_cast
    ring
  exact (Nat.cast_le.mpr hnat_tot).trans_eq hcast

/-- **Theorem 2 (`thmintro:mmfvsvc`, `main.tex:207-210`)**: **Max Min FVS** is decidable in time
$O(2^{21\,\mathsf{vc}(G)\log_2(\mathsf{vc}(G) + 2) + 3} \cdot (|\mathrm{enc}(x)| + 1)^c) =
2^{O(\mathsf{vc}(G)\log\mathsf{vc}(G))} |\mathrm{enc}(x)|^{O(1)}$. -/
theorem theorem_2_mmfvs_vc_fpt :
    ∃ c : ℕ, DecidableInTimeO MaxMinFVS encMaxMinFVS
      (fun x => (2 : ℝ) ^ (21 * (x.graph.vertexCoverNum : ℝ) *
        Real.logb 2 (x.graph.vertexCoverNum + 2) + 3) *
        ((encMaxMinFVS x).length + 1) ^ c) := by
  obtain ⟨c, htime⟩ := computableInTimeO_decideMaxMinFVSVC
  refine ⟨c, ?_⟩
  have hdec : DecidableInTimeO MaxMinFVS encMaxMinFVS
      (fun x => (2 : ℝ) ^ (vcTotalBits x.graph.vertexCoverNum : ℝ) *
        ((encMaxMinFVS x).length + 1) ^ c) :=
    decidableInTimeO_iff_exists_computableInTimeO.mpr
      ⟨decideMaxMinFVSVC, fun x => (decideMaxMinFVSVC_eq_true_iff x).symm, htime⟩
  refine hdec.mono 1 (fun x => ?_) (fun _ => by positivity)
  set t := x.graph.vertexCoverNum
  have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 ((t : ℝ) + 2) := by
    have h2 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
    rw [← h2]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num)
      (by linarith [Nat.cast_nonneg (α := ℝ) t])
  have hnatlog_le : (Nat.log 2 (t + 2) : ℝ) ≤ Real.logb 2 ((t : ℝ) + 2) := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 (t + 2)) ≤ (t : ℝ) + 2 := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : t + 2 ≠ 0)
    have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hpow
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hle
  have hbits_le : (vcTotalBits t : ℝ) ≤ 21 * (t : ℝ) * Real.logb 2 ((t : ℝ) + 2) + 3 := by
    have hnat : (vcTotalBits t : ℝ) ≤ 7 * (t : ℝ) * ((Nat.log 2 (t + 2) : ℝ) + 2) + 3 := by
      exact_mod_cast vcTotalBits_le t
    have h1 : (Nat.log 2 (t + 2) : ℝ) + 2 ≤ 3 * Real.logb 2 ((t : ℝ) + 2) := by linarith
    have h2 : 7 * (t : ℝ) * ((Nat.log 2 (t + 2) : ℝ) + 2) ≤
        7 * (t : ℝ) * (3 * Real.logb 2 ((t : ℝ) + 2)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  have h2le : (2 : ℝ) ^ (vcTotalBits t : ℝ) ≤
      (2 : ℝ) ^ (21 * (t : ℝ) * Real.logb 2 ((t : ℝ) + 2) + 3) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hbits_le
  have hpow_nn : (0 : ℝ) ≤ ((encMaxMinFVS x).length + 1 : ℝ) ^ c := by positivity
  have hmul := mul_le_mul_of_nonneg_right h2le hpow_nn
  push_cast
  linarith

/-- **Corollary of Theorem 2**: **Max Min FVS** belongs to the fixed-parameter tractable class
`FPT` when parameterized by the vertex cover number `vc(G)`. -/
theorem theorem_2_MaxMinFVS_mem_FPT_vc :
    MaxMinFVS ∈ FPT encMaxMinFVS (fun x => x.graph.vertexCoverNum) := by
  rw [mem_FPT]
  obtain ⟨c, htime⟩ := computableInTimeO_decideMaxMinFVSVC
  refine ⟨fun t => 2 ^ vcTotalBits t, c, ?_⟩
  rw [decidableInTimeO_iff_exists_computableInTimeO]
  refine ⟨decideMaxMinFVSVC, fun x => (decideMaxMinFVSVC_eq_true_iff x).symm, ?_⟩
  refine htime.mono 1 (fun x => ?_) (fun _ => by positivity)
  rw [Real.rpow_natCast]
  push_cast
  linarith

end Theorem2Proof

/-! ### Concrete non-degenerate joint witnesses on the `Graph`-encoded Figure 1 graph -/

section ConcreteWitnesses

/-- The `Cslib.Complexity.Graph` encoding of Figure 1 (`main.tex:207-239`): 6 vertices `0..5`
with vertex cover `{0, 1}` (`vc = 2`), minimum FVS `{0}` (`fvs = 1`), and maximum minimal FVS
`{2, 3, 4, 5}` (`opt = 4`). -/
def figure1EncodedGraph : Graph :=
  { vertices := [0, 1, 2, 3, 4, 5]
    edges := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5)] }

private lemma isAcyclic_of_deg_le_one {α : Type*} {H : SimpleGraph α}
    (hdeg : ∀ x y z : α, H.Adj x y → H.Adj x z → y = z) : H.IsAcyclic := by
  intro v p hp
  rcases p with _ | ⟨h1, _ | ⟨h2, p2⟩⟩
  · have := hp.three_le_length; simp at this
  · have := hp.three_le_length; simp at this
  · have hvw := hdeg _ _ _ h1.symm h2
    have hnotmem := (List.nodup_cons.mp hp.edges_nodup).1
    apply hnotmem
    refine List.mem_cons.mpr (Or.inl ?_)
    subst hvw
    exact Sym2.eq_swap

/-- Joint non-degenerate ground witnesses on `figure1EncodedGraph`: `vc = 2`, `opt = 4`,
`(figure1EncodedGraph, 4) ∈ MaxMinFVS`, `(figure1EncodedGraph, 5) ∉ MaxMinFVS`, and
`decideMaxMinFVSVC` agrees on both instances. -/
theorem figure1EncodedGraph_witness :
    figure1EncodedGraph.vertexCoverNum = 2 ∧
    graphOptFVS figure1EncodedGraph = 4 ∧
    (⟨figure1EncodedGraph, 4⟩ : MaxMinFVSInstance) ∈ MaxMinFVS ∧
    (⟨figure1EncodedGraph, 5⟩ : MaxMinFVSInstance) ∉ MaxMinFVS ∧
    decideMaxMinFVSVC ⟨figure1EncodedGraph, 4⟩ = true ∧
    decideMaxMinFVSVC ⟨figure1EncodedGraph, 5⟩ = false := by
  classical
  have hadj_iff : ∀ a b : {v // v ∈ figure1EncodedGraph.vertices},
      figure1EncodedGraph.induced.Adj a b ↔ a.1 ≠ b.1 ∧ (a.1 < 2 ∨ b.1 < 2) := by
    intro a b
    have ha := a.2; have hb := b.2
    simp only [figure1EncodedGraph, List.mem_cons, List.not_mem_nil, or_false] at ha hb
    change (a.1 ≠ b.1 ∧ ((a.1, b.1) ∈ figure1EncodedGraph.edges ∨
      (b.1, a.1) ∈ figure1EncodedGraph.edges)) ↔ (a.1 ≠ b.1 ∧ (a.1 < 2 ∨ b.1 < 2))
    rcases ha with ha | ha | ha | ha | ha | ha <;>
      rcases hb with hb | hb | hb | hb | hb | hb <;>
      simp [figure1EncodedGraph, ha, hb]
  have hopt4 : graphOptFVS figure1EncodedGraph = 4 := by
    have h4 : (⟨figure1EncodedGraph, 4⟩ : MaxMinFVSInstance) ∈ MaxMinFVS := by
      rw [mem_MaxMinFVS_iff]
      let S4 : Finset {v // v ∈ figure1EncodedGraph.vertices} :=
        Finset.univ.filter fun v => 2 ≤ v.1
      have hS4_card : S4.card = 4 := by
        have hbij : S4.card = ({2, 3, 4, 5} : Finset ℕ).card := by
          refine Finset.card_bij (fun v _ => v.1) (fun v hv => ?_)
            (fun _ _ _ _ h => Subtype.ext h) (fun n hn => ?_)
          · have h2 := (Finset.mem_filter.mp hv).2
            have hv' := v.2
            simp only [figure1EncodedGraph, List.mem_cons, List.not_mem_nil, or_false] at hv'
            simp only [Finset.mem_insert, Finset.mem_singleton]
            omega
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hn
            have hnV : n ∈ figure1EncodedGraph.vertices := by
              simp only [figure1EncodedGraph, List.mem_cons, List.not_mem_nil, or_false]; omega
            exact ⟨⟨n, hnV⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, rfl⟩
        rw [hbij]; decide
      refine ⟨S4, ?_, by dsimp only; omega⟩
      rw [isMinimalFeedbackVertexSet_iff]
      constructor
      · rw [SimpleGraph.isFeedbackVertexSet_iff]
        apply isAcyclic_of_deg_le_one
        intro x y z hxy hxz
        have hx : x.1.1 < 2 := by
          have := x.2; simp only [Set.mem_compl_iff, Finset.mem_coe, S4, Finset.mem_filter,
            Finset.mem_univ, true_and, not_le] at this; exact this
        have hy' : y.1.1 < 2 := by
          have := y.2; simp only [Set.mem_compl_iff, Finset.mem_coe, S4, Finset.mem_filter,
            Finset.mem_univ, true_and, not_le] at this; exact this
        have hz' : z.1.1 < 2 := by
          have := z.2; simp only [Set.mem_compl_iff, Finset.mem_coe, S4, Finset.mem_filter,
            Finset.mem_univ, true_and, not_le] at this; exact this
        have h1 := (hadj_iff x.1 y.1).mp hxy
        have h2 := (hadj_iff x.1 z.1).mp hxz
        exact Subtype.ext (Subtype.ext (by omega))
      · intro v hvS hFVS
        have hv2 : 2 ≤ v.1 := (Finset.mem_filter.mp hvS).2
        have h0V : 0 ∈ figure1EncodedGraph.vertices := by decide
        have h1V : 1 ∈ figure1EncodedGraph.vertices := by decide
        have h0c : (⟨0, h0V⟩ : {u // u ∈ figure1EncodedGraph.vertices}) ∈
            ((S4 : Set _) \ {v})ᶜ := by
          intro h; have := (Finset.mem_filter.mp h.1).2; dsimp only at this; omega
        have h1c : (⟨1, h1V⟩ : {u // u ∈ figure1EncodedGraph.vertices}) ∈
            ((S4 : Set _) \ {v})ᶜ := by
          intro h; have := (Finset.mem_filter.mp h.1).2; dsimp only at this; omega
        have hvc : v ∈ ((S4 : Set _) \ {v})ᶜ := fun h => h.2 rfl
        refine not_isAcyclic_of_triangle
          (u := (⟨⟨0, h0V⟩, h0c⟩ : {u // u ∈ ((S4 : Set _) \ {v})ᶜ}))
          (v := ⟨⟨1, h1V⟩, h1c⟩) (w := ⟨v, hvc⟩) ?_ ?_ ?_
          (SimpleGraph.isFeedbackVertexSet_iff.mp hFVS)
        · exact (hadj_iff ⟨0, h0V⟩ ⟨1, h1V⟩).mpr
            ⟨by dsimp only; omega, Or.inl (by dsimp only; omega)⟩
        · exact (hadj_iff ⟨1, h1V⟩ v).mpr
            ⟨by dsimp only; omega, Or.inl (by dsimp only; omega)⟩
        · exact (hadj_iff v ⟨0, h0V⟩).mpr
            ⟨by dsimp only; omega, Or.inr (by dsimp only; omega)⟩
    have hnot5 : (⟨figure1EncodedGraph, 5⟩ : MaxMinFVSInstance) ∉ MaxMinFVS := by
      rw [mem_MaxMinFVS_iff]
      rintro ⟨S, hS, h5⟩
      dsimp only at S hS h5
      have hVcard : Fintype.card {v // v ∈ figure1EncodedGraph.vertices} = 6 := by
        rw [Fintype.card_of_subtype (Finset.mk {0, 1, 2, 3, 4, 5} (by decide))
          (fun x => by simp [figure1EncodedGraph])]
        decide
      have hSc_le1 : Sᶜ.card ≤ 1 := by
        have := Finset.card_add_card_compl S
        omega
      have h0V : 0 ∈ figure1EncodedGraph.vertices := by decide
      have h1V : 1 ∈ figure1EncodedGraph.vertices := by decide
      have hex_ge2 : ∃ v ∈ S, 2 ≤ v.1 := by
        by_contra hall; push Not at hall
        have hsub : S ⊆ {⟨0, h0V⟩, ⟨1, h1V⟩} := by
          intro v hv
          have hv2 := hall v hv
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases (by omega : v.1 = 0 ∨ v.1 = 1) with h0 | h1
          · exact Or.inl (Subtype.ext h0)
          · exact Or.inr (Subtype.ext h1)
        have h2 : ({⟨0, h0V⟩, ⟨1, h1V⟩} :
            Finset {v // v ∈ figure1EncodedGraph.vertices}).card ≤ 2 :=
          (Finset.card_insert_le _ _).trans (by simp)
        have := (Finset.card_le_card hsub).trans h2
        omega
      obtain ⟨v, hvS, _⟩ := hex_ge2
      refine (isMinimalFeedbackVertexSet_iff.mp hS).2 v hvS ?_
      rw [SimpleGraph.isFeedbackVertexSet_iff]
      apply isAcyclic_of_deg_le_one
      intro x y z hxy hxz
      have hmem2 : ∀ w : {u // u ∈ ((S : Set _) \ {v})ᶜ}, w.1 = v ∨ w.1 ∈ Sᶜ := by
        intro w
        have hw := w.2
        simp only [Set.mem_compl_iff, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff,
          not_and, not_not] at hw
        by_cases hS' : w.1 ∈ S
        · exact Or.inl (hw hS')
        · exact Or.inr (Finset.mem_compl.mpr hS')
      have hne_yz : y.1 ≠ z.1 → False := by
        intro hne
        have hxy' := (hadj_iff x.1 y.1).mp hxy
        have hxz' := (hadj_iff x.1 z.1).mp hxz
        rcases hmem2 y with hy_v | hy_c <;> rcases hmem2 z with hz_v | hz_c
        · exact hne (hy_v.trans hz_v.symm)
        · rcases hmem2 x with hx_v | hx_c
          · rw [hx_v, hy_v] at hxy'; exact hxy'.1 rfl
          · have hxc : x.1 = z.1 := Finset.card_le_one.mp hSc_le1 _ hx_c _ hz_c
            rw [hxc] at hxz'; exact hxz'.1 rfl
        · rcases hmem2 x with hx_v | hx_c
          · rw [hx_v, hz_v] at hxz'; exact hxz'.1 rfl
          · have hxc : x.1 = y.1 := Finset.card_le_one.mp hSc_le1 _ hx_c _ hy_c
            rw [hxc] at hxy'; exact hxy'.1 rfl
        · exact hne (Finset.card_le_one.mp hSc_le1 _ hy_c _ hz_c)
      by_contra hne
      exact hne_yz (fun h => hne (Subtype.ext h))
    have hge4 : 4 ≤ graphOptFVS figure1EncodedGraph :=
      mem_MaxMinFVS_iff_le_graphOptFVS.mp h4
    have hlt5 : ¬ (5 ≤ graphOptFVS figure1EncodedGraph) := fun h =>
      hnot5 (mem_MaxMinFVS_iff_le_graphOptFVS.mpr h)
    omega
  have hvc2 : figure1EncodedGraph.vertexCoverNum = 2 := by
    refine le_antisymm ?_ ?_
    · have hmem : (⟨figure1EncodedGraph, 2⟩ : VertexCoverInstance) ∈ VertexCover := by
        rw [mem_VertexCover_iff]
        refine ⟨{0, 1}, by decide, ?_, by decide⟩
        intro u hu v hv hadj
        have h1 := hadj.2
        simp only [figure1EncodedGraph, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq] at h1
        rcases h1 with h | h <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      exact Graph.vertexCoverNum_le_of_mem_VertexCover hmem
    · have hmem := Graph.vertexCoverNum_mem_VertexCover figure1EncodedGraph
      obtain ⟨S, hSV, hScov, hScard⟩ := mem_VertexCover_iff.mp hmem
      dsimp only at hScard
      by_contra hlt
      have hle1 : S.card ≤ 1 := by omega
      have h01 : 0 ∈ S ∨ 1 ∈ S := hScov 0 (by decide) 1 (by decide) ⟨by decide, Or.inl (by decide)⟩
      rcases h01 with h0 | h1
      · have hS0 : S = {0} := Finset.eq_singleton_iff_unique_mem.mpr
          ⟨h0, fun x hx => by
            have := Finset.card_le_one.mp hle1 x hx 0 h0; exact this⟩
        have h12 := hScov 1 (by decide) 2 (by decide) ⟨by decide, Or.inl (by decide)⟩
        rw [hS0] at h12; simp at h12
      · have hS1 : S = {1} := Finset.eq_singleton_iff_unique_mem.mpr
          ⟨h1, fun x hx => by
            have := Finset.card_le_one.mp hle1 x hx 1 h1; exact this⟩
        have h02 := hScov 0 (by decide) 2 (by decide) ⟨by decide, Or.inl (by decide)⟩
        rw [hS1] at h02; simp at h02
  have hm4 : (⟨figure1EncodedGraph, 4⟩ : MaxMinFVSInstance) ∈ MaxMinFVS :=
    mem_MaxMinFVS_iff_le_graphOptFVS.mpr (by dsimp only; omega)
  have hm5 : (⟨figure1EncodedGraph, 5⟩ : MaxMinFVSInstance) ∉ MaxMinFVS := by
    rw [mem_MaxMinFVS_iff_le_graphOptFVS]; dsimp only; omega
  refine ⟨hvc2, hopt4, hm4, hm5, (decideMaxMinFVSVC_eq_true_iff _).mpr hm4, ?_⟩
  exact Bool.eq_false_iff.mpr fun h => hm5 ((decideMaxMinFVSVC_eq_true_iff _).mp h)

end ConcreteWitnesses

end Papers.arxiv_2208_01953
