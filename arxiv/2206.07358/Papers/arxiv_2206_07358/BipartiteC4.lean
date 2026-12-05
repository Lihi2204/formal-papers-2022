module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Krithika, Roohani Sharma, Prafullkumar
   Tale, "The Complexity of Contracting Bipartite Graphs into Small Cycles", arXiv:2206.07358,
   https://arxiv.org/abs/2206.07358, DOI: https://doi.org/10.46298/dmtcs.14658. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07358.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import Mathlib.Tactic.FinCases

/-!
# C₄-Contractibility on Bipartite Graphs (Section 4, Theorem 2)

Formalizes Section 4 and proves Theorem 2 of Krithika, Sharma, and Tale (`arXiv:2206.07358`):
`C_4`-Contractibility is `NP`-complete on bipartite graphs.

## Main definitions

* `Papers.arxiv_2206_07358.C4HalfVert`, `Papers.arxiv_2206_07358.C4Vert`,
  `Papers.arxiv_2206_07358.c4BipGraph`: the bipartite reduction graph `G` with bipartition
  `{V, V'}`, base vertices `{t, f, t', f'}`, variable gadgets `{x_i, y_i, z_i, x'_i, y'_i, z'_i}`,
  clause gadgets `{c_j, b_j, c'_j, b'_j}`, and degree-two twin sets `D, D'` for the pair family
  `𝒟` (`main-arXiv.tex:471-490`).
* `Papers.arxiv_2206_07358.c4PairFamily`, `Papers.arxiv_2206_07358.IsNiceC4WitnessStructure`:
  Definition 4.1 (`main-arXiv.tex:502-506`, properties (P1) and (P2)).
* `Papers.arxiv_2206_07358.toBipartiteC4`: polynomial-time reduction `CNF ℕ → Graph` from
  `PositiveNAESAT` to `BipartiteCycleContractibility 4`.

## Main results

* `Papers.arxiv_2206_07358.isBipartite_c4BipGraph`: `G` is bipartite (`main-arXiv.tex:490`).
* `Papers.arxiv_2206_07358.exists_isNiceC4WitnessStructure`: Lemma 5.
* `Papers.arxiv_2206_07358.IsNiceC4WitnessStructure.base_pairwise_diff`: Lemma 6.
* `Papers.arxiv_2206_07358.c4BipGraph_contractible_of_posNAESat`: Lemma 7.
* `Papers.arxiv_2206_07358.posNAESat_of_c4BipGraph_contractible`: Lemma 8.
* `Papers.arxiv_2206_07358.bipartite_c4_contractibility_npComplete`,
  `Papers.arxiv_2206_07358.bipartite_c4_contractibility_promise_npHard`,
  `Papers.arxiv_2206_07358.c4_contractibility_npComplete`: Theorem 2.
-/

public section

namespace Papers.arxiv_2206_07358

open PaperLib.SimpleGraph PaperLib.Computability _root_.SimpleGraph Cslib.Complexity Cslib.Logic.PL
  Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Construction of the Bipartite Graph `G` and Duality Automorphism (Section 4.1) -/

/-- One bipartition class (`V` on the left `Sum.inl`, `V'` on the right `Sum.inr`) of the Section
4.1 bipartite graph `G` (`main-arXiv.tex:473-480`). Under `Sum.inl`, `main` is `t`, `aux` is `f`,
and `dAux`/`dC`/`dB` form `D` (adjacent to pairs `{f', t'}`, `{f', c'_j}`, `{f', b'_j}` in `V'`);
under `Sum.inr`, `main` is `f'`, `aux` is `t'`, and `dAux`/`dC`/`dB` form `D'` (adjacent to pairs
`{t, f}`, `{t, c_j}`, `{t, b_j}` in `V`). -/
inductive C4HalfVert (N M : ℕ) : Type
  /-- Primary base vertex (`t ∈ V` on left, `f' ∈ V'` on right). -/
  | main
  /-- Secondary base vertex (`f ∈ V` on left, `t' ∈ V'` on right). -/
  | aux
  /-- Primary variable vertex (`x_i ∈ V` or `x'_i ∈ V'`). -/
  | x (i : Fin N)
  /-- First auxiliary variable vertex (`y_i ∈ V` or `y'_i ∈ V'`). -/
  | y (i : Fin N)
  /-- Second auxiliary variable vertex (`z_i ∈ V` or `z'_i ∈ V'`). -/
  | z (i : Fin N)
  /-- First clause vertex (`c_j ∈ V` or `c'_j ∈ V'`). -/
  | c (j : Fin M)
  /-- Second clause vertex (`b_j ∈ V` or `b'_j ∈ V'`). -/
  | b (j : Fin M)
  /-- Degree-two twin for `{t', f'}` (`d_{t',f',p} ∈ D`) or `{t, f}` (`d'_{t,f,p} ∈ D'`). -/
  | dAux (p : Fin 3)
  /-- Degree-two twin for `{f', c'_j}` (`d_{f',c'_j,p} ∈ D`) or `{t, c_j}` (`d'_{t,c_j,p} ∈ D'`).
  -/
  | dC (j : Fin M) (p : Fin 3)
  /-- Degree-two twin for `{f', b'_j}` (`d_{f',b'_j,p} ∈ D`) or `{t, b_j}` (`d'_{t,b_j,p} ∈ D'`).
  -/
  | dB (j : Fin M) (p : Fin 3)
  deriving DecidableEq, Fintype

/-- Full vertex set `V ⊕ V'` of the Section 4.1 bipartite graph `G` (`main-arXiv.tex:471-480`). -/
abbrev C4Vert (N M : ℕ) : Type :=
  C4HalfVert N M ⊕ C4HalfVert N M

/-- Base vertex `t ∈ V` (`main-arXiv.tex:474`). -/
abbrev c4T {N M : ℕ} : C4Vert N M := .inl .main

/-- Base vertex `f ∈ V` (`main-arXiv.tex:474`). -/
abbrev c4F {N M : ℕ} : C4Vert N M := .inl .aux

/-- Base vertex `t' ∈ V'` (`main-arXiv.tex:474`). -/
abbrev c4T' {N M : ℕ} : C4Vert N M := .inr .aux

/-- Base vertex `f' ∈ V'` (`main-arXiv.tex:474`). -/
abbrev c4F' {N M : ℕ} : C4Vert N M := .inr .main

/-- Whether a half-vertex belongs to the degree-two twin block (`D` on left, `D'` on right). -/
def C4HalfVert.IsTwin {N M : ℕ} : C4HalfVert N M → Prop
  | .dAux _ => True
  | .dC _ _ => True
  | .dB _ _ => True
  | _ => False

/-- Partner in the opposite half adjacent to a twin vertex alongside `.main`. -/
def C4HalfVert.twinPartner {N M : ℕ} : C4HalfVert N M → C4HalfVert N M
  | .dAux _ => .aux
  | .dC j _ => .c j
  | .dB j _ => .b j
  | u => u

/-- Twin set `D ⊆ V` (common neighbors of pairs in `𝒟` inside `V'`; `main-arXiv.tex:479`). -/
def c4SetD (N M : ℕ) : Set (C4Vert N M) :=
  {w | ∃ u : C4HalfVert N M, u.IsTwin ∧ w = .inl u}

/-- Twin set `D' ⊆ V'` (common neighbors of pairs in `𝒟` inside `V`; `main-arXiv.tex:479`). -/
def c4SetD' (N M : ℕ) : Set (C4Vert N M) :=
  {w | ∃ v : C4HalfVert N M, v.IsTwin ∧ w = .inr v}

/-- Symmetric cross-bipartition adjacency between `u ∈ V` and `v ∈ V'` (`main-arXiv.tex:474-480`).
-/
private def c4Cross {N M : ℕ} (app : Fin N → Fin M → Prop) :
    C4HalfVert N M → C4HalfVert N M → Prop
  | .main, .aux | .aux, .main => True
  | .main, .x _ | .main, .y _ | .main, .z _ => True
  | .aux, .x _ | .aux, .y _ | .aux, .z _ => True
  | .x _, .main | .y _, .main | .z _, .main => True
  | .x _, .aux | .y _, .aux | .z _, .aux => True
  | .x i, .x i' | .x i, .y i' | .x i, .z i' => i = i'
  | .y i, .x i' | .z i, .x i' => i = i'
  | .c _, .main | .b _, .main | .main, .c _ | .main, .b _ => True
  | .c j, .x i | .b j, .x i | .x i, .c j | .x i, .b j => app i j
  | .main, .dAux _ | .aux, .dAux _ | .dAux _, .main | .dAux _, .aux => True
  | .main, .dC _ _ | .dC _ _, .main => True
  | .c j, .dC j' _ | .dC j' _, .c j => j = j'
  | .main, .dB _ _ | .dB _ _, .main => True
  | .b j, .dB j' _ | .dB j' _, .b j => j = j'
  | _, _ => False

private lemma c4Cross_comm {N M : ℕ} {app : Fin N → Fin M → Prop} (u v : C4HalfVert N M) :
    c4Cross app u v ↔ c4Cross app v u := by
  cases u <;> cases v <;> simp [c4Cross, eq_comm]

/-- The bipartite reduction graph `G` of Section 4.1 (`main-arXiv.tex:471-490`). -/
def c4BipGraph {N M : ℕ} (app : Fin N → Fin M → Prop) : _root_.SimpleGraph (C4Vert N M) where
  Adj
    | .inl u, .inr v => c4Cross app u v
    | .inr v, .inl u => c4Cross app u v
    | _, _ => False
  symm := ⟨by rintro (u | v) (u' | v') h <;> exact h⟩
  loopless := ⟨by rintro (u | v) h <;> exact h⟩

/-- Self-duality automorphism of `c4BipGraph app` swapping `(V, t, f, D)` with `(V', f', t', D')`.
-/
def c4DualIso {N M : ℕ} (app : Fin N → Fin M → Prop) : c4BipGraph app ≃g c4BipGraph app where
  toEquiv := Equiv.sumComm (C4HalfVert N M) (C4HalfVert N M)
  map_rel_iff' := by
    rintro (u | v) (u' | v') <;> simp [c4BipGraph, c4Cross_comm]

/-- `c4BipGraph app` is bipartite with bipartition `{V, V'}` (`main-arXiv.tex:490`). -/
theorem isBipartite_c4BipGraph {N M : ℕ} (app : Fin N → Fin M → Prop) :
    (c4BipGraph app).IsBipartite :=
  ⟨Coloring.mk (fun | .inl _ => 0 | .inr _ => 1) fun {a b} hab ↦ by
    cases a <;> cases b <;> simp [c4BipGraph] at hab ⊢⟩

private lemma c4Twin_adj_inr {N M : ℕ} {app : Fin N → Fin M → Prop} {d : C4HalfVert N M}
    (hd : d.IsTwin) (w : C4Vert N M) :
    (c4BipGraph app).Adj (.inr d) w ↔ w = .inl .main ∨ w = .inl d.twinPartner := by
  cases d <;> simp only [C4HalfVert.IsTwin] at hd
  all_goals
    rcases w with u | v
    · cases u <;> simp [c4BipGraph, c4Cross, C4HalfVert.twinPartner, eq_comm]
    · simp [c4BipGraph]

private lemma c4Twin_adj_inl {N M : ℕ} {app : Fin N → Fin M → Prop} {d : C4HalfVert N M}
    (hd : d.IsTwin) (w : C4Vert N M) :
    (c4BipGraph app).Adj (.inl d) w ↔ w = .inr .main ∨ w = .inr d.twinPartner := by
  have h := c4Twin_adj_inr (app := app) hd ((c4DualIso app) w)
  have hadj : (c4BipGraph app).Adj (.inr d) ((c4DualIso app) w) ↔ (c4BipGraph app).Adj (.inl d) w :=
    (c4DualIso app).map_rel_iff (a := .inl d) (b := w)
  rw [hadj] at h
  refine h.trans ?_
  rcases w with u | v <;> simp [c4DualIso]

/-! ### 2. Section 4.2: Nice `C_4`-Witness Structures (Definition 4.1, Lemmas 5 and 6) -/

/-- The collection `𝒟` of vertex pairs `{t, f}, {t', f'}` together with `{t, c_j}, {t, b_j},
{f', c'_j}, {f', b'_j}` for all `j ∈ [M]` (`main-arXiv.tex:478-479`). -/
def c4PairFamily (N M : ℕ) : Set (Sym2 (C4Vert N M)) :=
  {s(c4T, c4F), s(c4T', c4F')} ∪
    {e | ∃ j : Fin M,
      e = s(c4T, .inl (.c j)) ∨ e = s(c4T, .inl (.b j)) ∨
      e = s(c4F', .inr (.c j)) ∨ e = s(c4F', .inr (.b j))}

/-- **Definition 4.1** (`main-arXiv.tex:502-506`): a `C_4`-witness structure `𝒲` of `G` is *nice*
if (P1) every pair `{u, v} ∈ 𝒟` lies in the same or adjacent witness sets, and (P2) every vertex in
`D ∪ D'` is in a big witness set, every vertex in `D'` is in the same witness set as `t`, and every
vertex in `D` is in the same witness set as `f'`. -/
@[expose] def IsNiceC4WitnessStructure {N M : ℕ} (app : Fin N → Fin M → Prop)
    (𝒲 : Fin 4 → Set (C4Vert N M)) : Prop :=
  IsWitnessStructure (c4BipGraph app) (cycleGraph 4) 𝒲 ∧
  (∀ {u v : C4Vert N M}, s(u, v) ∈ c4PairFamily N M →
    ∀ {ku kv : Fin 4}, u ∈ 𝒲 ku → v ∈ 𝒲 kv → ku = kv ∨ (cycleGraph 4).Adj ku kv) ∧
  (∀ w ∈ c4SetD N M ∪ c4SetD' N M, ∀ {k : Fin 4}, w ∈ 𝒲 k → IsBigWitnessSet (𝒲 k)) ∧
  (∀ {k : Fin 4}, c4T ∈ 𝒲 k → c4SetD' N M ⊆ 𝒲 k) ∧
  (∀ {k : Fin 4}, c4F' ∈ 𝒲 k → c4SetD N M ⊆ 𝒲 k)

private lemma c4_all_witness_p1_and_big {N M : ℕ} {app : Fin N → Fin M → Prop}
    {𝒲 : Fin 4 → Set (C4Vert N M)}
    (h𝒲 : IsWitnessStructure (c4BipGraph app) (cycleGraph 4) 𝒲) :
    (∀ {u v : C4Vert N M}, s(u, v) ∈ c4PairFamily N M →
      ∀ {ku kv : Fin 4}, u ∈ 𝒲 ku → v ∈ 𝒲 kv → ku = kv ∨ (cycleGraph 4).Adj ku kv) ∧
    (∀ w ∈ c4SetD N M ∪ c4SetD' N M, ∀ {k : Fin 4}, w ∈ 𝒲 k → IsBigWitnessSet (𝒲 k)) := by
  have htriple_inr : ∀ (mk : Fin 3 → C4HalfVert N M) (u : C4HalfVert N M),
      Function.Injective mk → (∀ p, (mk p).IsTwin) → (∀ p, (mk p).twinPartner = u) →
      (∀ {ku kv}, (c4T : C4Vert N M) ∈ 𝒲 ku → Sum.inl u ∈ 𝒲 kv →
        ku = kv ∨ (cycleGraph 4).Adj ku kv) ∧
      (∀ (p : Fin 3) {kd}, Sum.inr (mk p) ∈ 𝒲 kd → IsBigWitnessSet (𝒲 kd)) := by
    intro mk u hinj htw hpart
    refine c4_witness_of_three_degree_two_twins h𝒲 (d := fun p ↦ .inr (mk p))
      (fun _ _ h ↦ hinj (Sum.inr.inj h))
      (fun p ↦ (c4Twin_adj_inr (htw p) c4T).mpr (Or.inl rfl))
      (fun p ↦ (c4Twin_adj_inr (htw p) (.inl u)).mpr (Or.inr (by rw [hpart p])))
      (fun p z hz ↦ by simpa [hpart p] using (c4Twin_adj_inr (htw p) z).mp hz)
  have htriple_inl : ∀ (mk : Fin 3 → C4HalfVert N M) (v : C4HalfVert N M),
      Function.Injective mk → (∀ p, (mk p).IsTwin) → (∀ p, (mk p).twinPartner = v) →
      (∀ {ku kv}, (c4F' : C4Vert N M) ∈ 𝒲 ku → Sum.inr v ∈ 𝒲 kv →
        ku = kv ∨ (cycleGraph 4).Adj ku kv) ∧
      (∀ (p : Fin 3) {kd}, Sum.inl (mk p) ∈ 𝒲 kd → IsBigWitnessSet (𝒲 kd)) := by
    intro mk v hinj htw hpart
    refine c4_witness_of_three_degree_two_twins h𝒲 (d := fun p ↦ .inl (mk p))
      (fun _ _ h ↦ hinj (Sum.inl.inj h))
      (fun p ↦ (c4Twin_adj_inl (htw p) c4F').mpr (Or.inl rfl))
      (fun p ↦ (c4Twin_adj_inl (htw p) (.inr v)).mpr (Or.inr (by rw [hpart p])))
      (fun p z hz ↦ by simpa [hpart p] using (c4Twin_adj_inl (htw p) z).mp hz)
  have htf := htriple_inr .dAux .aux (fun _ _ h ↦ by cases h; rfl) (fun _ ↦ trivial) (fun _ ↦ rfl)
  have ht'f' := htriple_inl .dAux .aux (fun _ _ h ↦ by cases h; rfl) (fun _ ↦ trivial)
    (fun _ ↦ rfl)
  have htc : ∀ j, _ := fun j ↦ htriple_inr (.dC j) (.c j)
    (fun _ _ h ↦ by cases h; rfl) (fun _ ↦ trivial) (fun _ ↦ rfl)
  have htb : ∀ j, _ := fun j ↦ htriple_inr (.dB j) (.b j)
    (fun _ _ h ↦ by cases h; rfl) (fun _ ↦ trivial) (fun _ ↦ rfl)
  have hf'c' : ∀ j, _ := fun j ↦ htriple_inl (.dC j) (.c j)
    (fun _ _ h ↦ by cases h; rfl) (fun _ ↦ trivial) (fun _ ↦ rfl)
  have hf'b' : ∀ j, _ := fun j ↦ htriple_inl (.dB j) (.b j)
    (fun _ _ h ↦ by cases h; rfl) (fun _ ↦ trivial) (fun _ ↦ rfl)
  have hsymm : ∀ {a b : C4Vert N M},
      (∀ {ka kb}, a ∈ 𝒲 ka → b ∈ 𝒲 kb → ka = kb ∨ (cycleGraph 4).Adj ka kb) →
      ∀ {u v}, s(u, v) = s(a, b) →
      ∀ {ku kv}, u ∈ 𝒲 ku → v ∈ 𝒲 kv → ku = kv ∨ (cycleGraph 4).Adj ku kv := by
    intro a b hab u v heq ku kv hu hv
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hab hu hv
    · exact (hab hv hu).imp Eq.symm Adj.symm
  refine ⟨fun {u v} hmem {ku kv} hu hv ↦ ?_, fun w hw {k} hwk ↦ ?_⟩
  · rcases hmem with (heq | heq) | ⟨j, heq | heq | heq | heq⟩
    · exact hsymm htf.1 heq hu hv
    · exact hsymm (fun ha hb ↦ (ht'f'.1 hb ha).imp Eq.symm Adj.symm) heq hu hv
    · exact hsymm (htc j).1 heq hu hv
    · exact hsymm (htb j).1 heq hu hv
    · exact hsymm (hf'c' j).1 heq hu hv
    · exact hsymm (hf'b' j).1 heq hu hv
  · rcases hw with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
    · cases d <;> simp only [C4HalfVert.IsTwin] at hd
      · exact ht'f'.2 _ hwk
      · exact (hf'c' _).2 _ hwk
      · exact (hf'b' _).2 _ hwk
    · cases d <;> simp only [C4HalfVert.IsTwin] at hd
      · exact htf.2 _ hwk
      · exact (htc _).2 _ hwk
      · exact (htb _).2 _ hwk

/-- **Lemma 5** (, `main-arXiv.tex:510-521`): if `G` is contractible to
`C_4`, then `G` admits a nice `C_4`-witness structure. -/
theorem exists_isNiceC4WitnessStructure {N M : ℕ} {app : Fin N → Fin M → Prop}
    (hcon : IsContractibleTo (c4BipGraph app) (cycleGraph 4)) :
    ∃ 𝒲 : Fin 4 → Set (C4Vert N M), IsNiceC4WitnessStructure app 𝒲 := by
  classical
  obtain ⟨𝒲₀, h𝒲₀⟩ := isContractibleTo_iff_exists_isWitnessStructure.mp hcon
  -- Step 1: induct on `|(D' \ 𝒲 kt)|` to absorb all vertices of `D'` into `𝒲 kt`.
  have habsorbD' : ∀ (m : ℕ) (𝒲 : Fin 4 → Set (C4Vert N M)) (kt : Fin 4),
      IsWitnessStructure (c4BipGraph app) (cycleGraph 4) 𝒲 → c4T ∈ 𝒲 kt →
      (c4SetD' N M \ 𝒲 kt).ncard = m →
      ∃ 𝒲₁ : Fin 4 → Set (C4Vert N M),
        IsWitnessStructure (c4BipGraph app) (cycleGraph 4) 𝒲₁ ∧ c4T ∈ 𝒲₁ kt ∧
        c4SetD' N M ⊆ 𝒲₁ kt := by
    intro m
    induction m with
    | zero =>
      intro 𝒲 kt h𝒲 hkt h0
      have hemp : c4SetD' N M \ 𝒲 kt = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp h0
      exact ⟨𝒲, h𝒲, hkt, Set.sdiff_eq_empty.mp hemp⟩
    | succ m ih =>
      intro 𝒲 kt h𝒲 hkt hm
      have hne_set : (c4SetD' N M \ 𝒲 kt).Nonempty :=
        (Set.ncard_pos (Set.toFinite _)).mp (by omega)
      obtain ⟨w, ⟨d, hd, rfl⟩, hnot_kt⟩ := hne_set
      obtain ⟨k₁, hdk₁⟩ := h𝒲.exists_mem (.inr d)
      have hne_k : kt ≠ k₁ := fun h ↦ hnot_kt (h ▸ hdk₁)
      have hbig := (c4_all_witness_p1_and_big h𝒲).2 (.inr d) (Or.inr ⟨d, hd, rfl⟩) hdk₁
      obtain ⟨z, hzk₁, hdz⟩ := h𝒲.exists_adj_mem_of_nontrivial hdk₁ hbig
      have hzp : z = .inl d.twinPartner :=
        ((c4Twin_adj_inr hd z).mp hdz).resolve_left fun hzt ↦ by
          subst hzt; exact hne_k (h𝒲.eq_of_mem hkt hzk₁)
      have hpk₁ : Sum.inl d.twinPartner ∈ 𝒲 k₁ := by rw [← hzp]; exact hzk₁
      have h𝒲' := h𝒲.reroute_degree_two hne_k hdk₁ hkt hpk₁
        ((c4Twin_adj_inr hd c4T).mpr (Or.inl rfl))
        ((c4Twin_adj_inr hd (.inl d.twinPartner)).mpr (Or.inr rfl))
        (fun z' hz' ↦ (c4Twin_adj_inr hd z').mp hz')
      have hdiff : c4SetD' N M \ insert (Sum.inr d) (𝒲 kt) =
          (c4SetD' N M \ 𝒲 kt) \ {Sum.inr d} := by
        ext x; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]; tauto
      have hmem_diff : (Sum.inr d : C4Vert N M) ∈ c4SetD' N M \ 𝒲 kt :=
        ⟨⟨d, hd, rfl⟩, hnot_kt⟩
      have hcard' : (c4SetD' N M \ insert (Sum.inr d) (𝒲 kt)).ncard = m := by
        rw [hdiff, Set.ncard_sdiff_singleton_of_mem hmem_diff, hm]; omega
      exact ih _ kt h𝒲' (by simp [hkt]) (by simpa using hcard')
  obtain ⟨kt, hkt₀⟩ := h𝒲₀.exists_mem c4T
  obtain ⟨𝒲₁, h𝒲₁, hkt₁, hD'₁⟩ := habsorbD' _ 𝒲₀ kt h𝒲₀ hkt₀ rfl
  -- Step 2: induct on `|(D \ 𝒲 kf')|` to absorb all vertices of `D` into `𝒲 kf'`,
  -- preserving `c4T ∈ 𝒲 kt` and `c4SetD' ⊆ 𝒲 kt` (since `D` is disjoint from `{t} ∪ D'`).
  have habsorbD : ∀ (m : ℕ) (𝒲 : Fin 4 → Set (C4Vert N M)) (kf : Fin 4),
      IsWitnessStructure (c4BipGraph app) (cycleGraph 4) 𝒲 →
      c4F' ∈ 𝒲 kf → c4T ∈ 𝒲 kt → c4SetD' N M ⊆ 𝒲 kt →
      (c4SetD N M \ 𝒲 kf).ncard = m →
      ∃ 𝒲₂ : Fin 4 → Set (C4Vert N M),
        IsWitnessStructure (c4BipGraph app) (cycleGraph 4) 𝒲₂ ∧
        c4F' ∈ 𝒲₂ kf ∧ c4T ∈ 𝒲₂ kt ∧ c4SetD' N M ⊆ 𝒲₂ kt ∧ c4SetD N M ⊆ 𝒲₂ kf := by
    intro m
    induction m with
    | zero =>
      intro 𝒲 kf h𝒲 hkf hkt hD' h0
      have hemp : c4SetD N M \ 𝒲 kf = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp h0
      exact ⟨𝒲, h𝒲, hkf, hkt, hD', Set.sdiff_eq_empty.mp hemp⟩
    | succ m ih =>
      intro 𝒲 kf h𝒲 hkf hkt hD' hm
      obtain ⟨w, ⟨d, hd, rfl⟩, hnot_kf⟩ :=
        (Set.ncard_pos (Set.toFinite (c4SetD N M \ 𝒲 kf))).mp (by omega)
      obtain ⟨k₁, hdk₁⟩ := h𝒲.exists_mem (.inl d)
      have hne_k : kf ≠ k₁ := fun h ↦ hnot_kf (h ▸ hdk₁)
      have hbig := (c4_all_witness_p1_and_big h𝒲).2 (.inl d) (Or.inl ⟨d, hd, rfl⟩) hdk₁
      obtain ⟨z, hzk₁, hdz⟩ := h𝒲.exists_adj_mem_of_nontrivial hdk₁ hbig
      have hzp : z = .inr d.twinPartner :=
        ((c4Twin_adj_inl hd z).mp hdz).resolve_left fun hzf ↦ by
          subst hzf; exact hne_k (h𝒲.eq_of_mem hkf hzk₁)
      have hpk₁ : Sum.inr d.twinPartner ∈ 𝒲 k₁ := by rw [← hzp]; exact hzk₁
      have h𝒲' := h𝒲.reroute_degree_two hne_k hdk₁ hkf hpk₁
        ((c4Twin_adj_inl hd c4F').mpr (Or.inl rfl))
        ((c4Twin_adj_inl hd (.inr d.twinPartner)).mpr (Or.inr rfl))
        (fun z' hz' ↦ (c4Twin_adj_inl hd z').mp hz')
      have ht_ne_d : (c4T : C4Vert N M) ≠ .inl d := fun h ↦ by
        cases Sum.inl.inj h; simp [C4HalfVert.IsTwin] at hd
      have hpres : ∀ x : C4Vert N M, x ∈ 𝒲 kt → x ≠ .inl d →
          x ∈ (if kt = kf then insert (Sum.inl d) (𝒲 kf)
               else if kt = k₁ then 𝒲 k₁ \ {Sum.inl d} else 𝒲 kt) := by
        intro x hx hne_d
        split_ifs with h1 h2
        · exact Or.inr (h1 ▸ hx)
        · exact ⟨h2 ▸ hx, hne_d⟩
        · exact hx
      have hmem_diff : (Sum.inl d : C4Vert N M) ∈ c4SetD N M \ 𝒲 kf :=
        ⟨⟨d, hd, rfl⟩, hnot_kf⟩
      have hdiff : c4SetD N M \ insert (Sum.inl d) (𝒲 kf) =
          (c4SetD N M \ 𝒲 kf) \ {Sum.inl d} := by
        ext x; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]; tauto
      have hcard' : (c4SetD N M \ insert (Sum.inl d) (𝒲 kf)).ncard = m := by
        rw [hdiff, Set.ncard_sdiff_singleton_of_mem hmem_diff, hm]; omega
      refine ih _ kf h𝒲' (by simp [hkf]) (hpres c4T hkt ht_ne_d)
        (fun x hx ↦ hpres x (hD' hx) (by rintro rfl; rcases hx with ⟨_, _, h⟩; cases h))
        (by simpa using hcard')
  obtain ⟨kf, hkf₁⟩ := h𝒲₁.exists_mem c4F'
  obtain ⟨𝒲₂, h𝒲₂, hkf₂, hkt₂, hD'₂, hD₂⟩ := habsorbD _ 𝒲₁ kf h𝒲₁ hkf₁ hkt₁ hD'₁ rfl
  have ⟨hp1, hbig⟩ := c4_all_witness_p1_and_big h𝒲₂
  exact ⟨𝒲₂, h𝒲₂, hp1, hbig,
    fun hk ↦ h𝒲₂.eq_of_mem hkt₂ hk ▸ hD'₂,
    fun hk ↦ h𝒲₂.eq_of_mem hkf₂ hk ▸ hD₂⟩

private lemma IsNiceC4WitnessStructure.dual {N M : ℕ} {app : Fin N → Fin M → Prop}
    {𝒲 : Fin 4 → Set (C4Vert N M)} (hn : IsNiceC4WitnessStructure app 𝒲) :
    IsNiceC4WitnessStructure app (fun k ↦ (c4DualIso app) ⁻¹' 𝒲 k) := by
  rcases hn with ⟨h𝒲, _, _, hD', hD⟩
  let e := c4DualIso app
  have h𝒲_eq : IsWitnessStructure (c4BipGraph app) (cycleGraph 4) (fun k ↦ e ⁻¹' 𝒲 k) := by
    have hc := ((isContractionMap_of_iso e).comp h𝒲.isContractionMap).isWitnessStructure_preimage
    have hfun : (fun k ↦ (h𝒲.contractionMap ∘ e) ⁻¹' {k}) = fun k ↦ e ⁻¹' 𝒲 k := by
      funext k; ext x; change h𝒲.contractionMap (e x) = k ↔ e x ∈ 𝒲 k; simp
    exact hfun ▸ hc
  have ⟨hp1', hbig'⟩ := c4_all_witness_p1_and_big h𝒲_eq
  refine ⟨h𝒲_eq, hp1', hbig', fun hk ↦ ?_, fun hk ↦ ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact hD hk ⟨v, hv, rfl⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact hD' hk ⟨u, hu, rfl⟩

private lemma c4Cross_yz_only {N M : ℕ} {app : Fin N → Fin M → Prop} {i : Fin N}
    {u v : C4HalfVert N M} (hu : u = .y i ∨ u = .z i) (h : c4Cross app u v) :
    v = .main ∨ v = .aux ∨ v = .x i := by
  rcases hu with rfl | rfl <;> cases v <;>
    first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
      exact Or.inr (Or.inr (congrArg C4HalfVert.x h.symm)) | exact h.elim

private lemma c4_nice_ne_tf {N M : ℕ} {app : Fin N → Fin M → Prop}
    {𝒲' : Fin 4 → Set (C4Vert N M)} (h' : IsNiceC4WitnessStructure app 𝒲') :
    h'.1.contractionMap c4T ≠ h'.1.contractionMap c4F := by
  have hnot_opp : ∀ k : Fin 4, ¬ (cycleGraph 4).Adj k (k + 2) := fun k ↦ by fin_cases k <;> decide
  have hnot_opp' : ∀ k : Fin 4, ¬ (cycleGraph 4).Adj (k + 2) k := fun k ↦ by fin_cases k <;> decide
  have hne_opp : ∀ k : Fin 4, k + 2 ≠ k := fun k ↦ by fin_cases k <;> decide
  intro heq
  rcases h' with ⟨h𝒲, hp1, _, _, hD⟩
  obtain ⟨k, hk_def⟩ : ∃ k, h𝒲.contractionMap c4T = k := ⟨_, rfl⟩
  have ht : c4T ∈ 𝒲' k := h𝒲.contractionMap_eq_iff.mp hk_def
  have hf : c4F ∈ 𝒲' k := h𝒲.contractionMap_eq_iff.mp (heq.symm.trans hk_def)
  have hno_p1 : ∀ {a b : C4Vert N M}, s(a, b) ∈ c4PairFamily N M → a ∈ 𝒲' k → b ∉ 𝒲' (k + 2) :=
    fun hmem ha hb ↦ (hp1 hmem ha hb).elim (fun h ↦ hne_opp k h.symm) (hnot_opp k)
  have hf'_not : c4F' ∉ 𝒲' (k + 2) := fun h ↦
    h𝒲.not_adj_of_not_adj (hne_opp k) (hnot_opp' k) h hf trivial
  have hnotD : ∀ d : C4HalfVert N M, d.IsTwin → Sum.inl d ∉ 𝒲' (k + 2) := fun d hd hwd ↦ by
    obtain ⟨kf, hkf⟩ := h𝒲.exists_mem c4F'
    exact hf'_not (h𝒲.eq_of_mem hwd (hD hkf ⟨d, hd, rfl⟩) ▸ hkf)
  let xyzSet : Set (C4Vert N M) :=
    {w | ∃ i : Fin N, w = .inl (.x i) ∨ w = .inl (.y i) ∨ w = .inl (.z i)}
  have hsub : 𝒲' (k + 2) ⊆ xyzSet := by
    rintro (u | v) hw
    · cases u
      · exact (hne_opp k (h𝒲.eq_of_mem hw ht)).elim
      · exact (hne_opp k (h𝒲.eq_of_mem hw hf)).elim
      · exact ⟨_, Or.inl rfl⟩
      · exact ⟨_, Or.inr (Or.inl rfl)⟩
      · exact ⟨_, Or.inr (Or.inr rfl)⟩
      · exact (hno_p1 (Or.inr ⟨_, Or.inl rfl⟩) ht hw).elim
      · exact (hno_p1 (Or.inr ⟨_, Or.inr (Or.inl rfl)⟩) ht hw).elim
      · exact (hnotD (.dAux _) trivial hw).elim
      · exact (hnotD (.dC _ _) trivial hw).elim
      · exact (hnotD (.dB _ _) trivial hw).elim
    · have hnt : ¬ (c4BipGraph app).Adj (.inr v) c4T :=
        h𝒲.not_adj_of_not_adj (hne_opp k) (hnot_opp' k) hw ht
      cases v
      · exact (hf'_not hw).elim
      all_goals exact (hnt trivial).elim
  have hind : (c4BipGraph app).IsIndepSet xyzSet := by
    rintro _ ⟨_, rfl | rfl | rfl⟩ _ ⟨_, rfl | rfl | rfl⟩ _ hadj <;> cases hadj
  obtain ⟨w, hw_eq⟩ := h𝒲.isSingletonWitnessSet_of_isIndepSet hind hsub
  have hw_mem : w ∈ 𝒲' (k + 2) := hw_eq ▸ Set.mem_singleton w
  have hw_xyz : w ∈ xyzSet := hsub hw_mem
  have ht'_side : ∀ {kt'}, c4T' ∈ 𝒲' kt' → kt' = k + 1 ∨ kt' = k + 3 := by
    intro kt' hkt'
    have h1 := h𝒲.eq_or_adj_of_adj hkt' ht trivial
    have h2 : (c4BipGraph app).Adj c4T' w := by
      rcases hw_xyz with ⟨i, rfl | rfl | rfl⟩ <;> trivial
    have h3 := h𝒲.eq_or_adj_of_adj hkt' hw_mem h2
    have hne2 : kt' ≠ k + 2 := fun h ↦ by
      have : c4T' = w := Set.mem_singleton_iff.mp (hw_eq ▸ h ▸ hkt')
      rcases hw_xyz with ⟨_, rfl | rfl | rfl⟩ <;> cases this
    have hne0 : kt' ≠ k := fun h ↦
      h𝒲.not_adj_of_not_adj (hne_opp k).symm (hnot_opp k) (h ▸ hkt') hw_mem h2
    revert h1 h3 hne0 hne2; fin_cases k <;> fin_cases kt' <;> decide
  have hf'_side : ∀ {kf'}, c4F' ∈ 𝒲' kf' → kf' = k + 1 ∨ kf' = k + 3 := by
    intro kf' hkf'
    have h1 := h𝒲.eq_or_adj_of_adj hkf' hf trivial
    have h2 : (c4BipGraph app).Adj c4F' w := by
      rcases hw_xyz with ⟨i, rfl | rfl | rfl⟩ <;> trivial
    have h3 := h𝒲.eq_or_adj_of_adj hkf' hw_mem h2
    have hne2 : kf' ≠ k + 2 := fun h ↦ hf'_not (h ▸ hkf')
    have hne0 : kf' ≠ k := fun h ↦
      h𝒲.not_adj_of_not_adj (hne_opp k).symm (hnot_opp k) (h ▸ hkf') hw_mem h2
    revert h1 h3 hne0 hne2; fin_cases k <;> fin_cases kf' <;> decide
  obtain ⟨ks, hks_t'⟩ := h𝒲.exists_mem c4T'
  obtain ⟨kf', hkf'⟩ := h𝒲.exists_mem c4F'
  have hks_eq : kf' = ks := by
    have hp := hp1 (Or.inl (Or.inr (Set.mem_singleton _))) hks_t' hkf'
    have hs1 := ht'_side hks_t'; have hs2 := hf'_side hkf'
    revert hp hs1 hs2; fin_cases k <;> fin_cases ks <;> fin_cases kf' <;> decide
  rw [hks_eq] at hkf'
  have hks_or := ht'_side hks_t'
  let ko : Fin 4 := if ks = k + 1 then k + 3 else k + 1
  have hko_ne : ko ≠ ks := by
    revert hks_or; dsimp only [ko]; fin_cases k <;> fin_cases ks <;> decide
  have hyz_singleton : ∀ (i : Fin N) (u u' : C4HalfVert N M),
      𝒲' (k + 2) = {.inl u} → u' ≠ u → u' ≠ .main →
      (∀ v : C4HalfVert N M, c4Cross app u v → v = .main ∨ v = .aux ∨ v = .x i) →
      (∀ v : C4HalfVert N M, c4Cross app u' v → v = .main ∨ v = .aux ∨ v = .x i) →
      c4Cross app u' .aux → c4Cross app u' (.x i) → False := by
    intro i u u' hsing hne1 hne2 hnu hnu' hu'a hu'x
    have hadj_ko : (cycleGraph 4).Adj (k + 2) ko := by
      revert hks_or; dsimp only [ko]; fin_cases k <;> fin_cases ks <;> decide
    obtain ⟨a, ha, b, hb, hab⟩ := h𝒲.exists_adj hadj_ko
    rw [hsing, Set.mem_singleton_iff] at ha; cases ha
    have hbx : b = .inr (.x i) := by
      rcases b with _ | v; · cases hab
      rcases hnu v hab with rfl | rfl | rfl
      · exact (hko_ne (h𝒲.eq_of_mem hb hkf')).elim
      · exact (hko_ne (h𝒲.eq_of_mem hb hks_t')).elim
      · rfl
    rw [hbx] at hb
    obtain ⟨ku', hku'⟩ := h𝒲.exists_mem (.inl u')
    have h1 := h𝒲.eq_or_adj_of_adj hku' hks_t' hu'a
    have h2 := h𝒲.eq_or_adj_of_adj hku' hb hu'x
    have hne2' : ku' ≠ k + 2 := fun h ↦
      hne1 (Sum.inl.inj (Set.mem_singleton_iff.mp (hsing ▸ h ▸ hku')))
    have hku'_k : ku' = k := by
      revert h1 h2 hne2' hks_or; dsimp only [ko]
      fin_cases k <;> fin_cases ks <;> fin_cases ku' <;> decide
    rw [hku'_k] at hku'
    obtain ⟨z, hzk, hu'z⟩ := h𝒲.exists_adj_mem_of_nontrivial hku'
      ⟨.inl u', hku', c4T, ht, fun h ↦ hne2 (Sum.inl.inj h)⟩
    rcases z with _ | v; · cases hu'z
    rcases hnu' v hu'z with rfl | rfl | rfl
    · have heq' := h𝒲.eq_of_mem hzk hkf'
      revert heq' hks_or; fin_cases k <;> fin_cases ks <;> decide
    · have heq' := h𝒲.eq_of_mem hzk hks_t'
      revert heq' hks_or; fin_cases k <;> fin_cases ks <;> decide
    · have heq' := h𝒲.eq_of_mem hzk hb
      revert heq' hks_or; dsimp only [ko]; fin_cases k <;> fin_cases ks <;> decide
  rcases hw_xyz with ⟨i, rfl | rfl | rfl⟩
  · have hyz'_in : ∀ (v : C4HalfVert N M), (v = .y i ∨ v = .z i) →
        ∀ {kv}, Sum.inr v ∈ 𝒲' kv → (kv = ks ∨ kv = ko) ∧
          ∀ z, (c4BipGraph app).Adj (.inr v) z → z ∈ 𝒲' k ∨ z ∈ 𝒲' (k + 2) := by
      intro v hv kv hkv
      have hnb : ∀ z, (c4BipGraph app).Adj (.inr v) z → z ∈ 𝒲' k ∨ z ∈ 𝒲' (k + 2) := by
        rintro (u | _) hz
        · rcases c4Cross_yz_only hv ((c4Cross_comm u v).mp hz) with rfl | rfl | rfl <;>
            [exact Or.inl ht; exact Or.inl hf; exact Or.inr hw_mem]
        · cases hz
      have hadj_t : (c4BipGraph app).Adj (.inr v) c4T := by rcases hv with rfl | rfl <;> trivial
      have hadj_x : (c4BipGraph app).Adj (.inr v) (.inl (.x i)) := by
        rcases hv with rfl | rfl <;> rfl
      have h1 := h𝒲.eq_or_adj_of_adj hkv ht hadj_t
      have h2 := h𝒲.eq_or_adj_of_adj hkv hw_mem hadj_x
      have hne2 : kv ≠ k + 2 := fun h ↦ by cases Set.mem_singleton_iff.mp (hw_eq ▸ h ▸ hkv)
      have hne0 : kv ≠ k := fun h ↦
        h𝒲.not_adj_of_not_adj (hne_opp k).symm (hnot_opp k) (h ▸ hkv) hw_mem hadj_x
      have hside : kv = ks ∨ kv = ko := by
        revert h1 h2 hne0 hne2 hks_or; dsimp only [ko]
        fin_cases k <;> fin_cases ks <;> fin_cases kv <;> decide
      exact ⟨hside, hnb⟩
    have hnot_ks : ∀ (v : C4HalfVert N M), (v = .y i ∨ v = .z i) → Sum.inr v ∉ 𝒲' ks := by
      intro v hv hvs
      have hv_ne : (Sum.inr v : C4Vert N M) ≠ c4T' := by rcases hv with rfl | rfl <;> simp
      obtain ⟨z, hzs, hvz⟩ := h𝒲.exists_adj_mem_of_nontrivial hvs ⟨_, hvs, c4T', hks_t', hv_ne⟩
      rcases (hyz'_in v hv hvs).2 z hvz with hzk | hzk2
      · have heq' := h𝒲.eq_of_mem hzs hzk
        revert heq' hks_or; fin_cases k <;> fin_cases ks <;> decide
      · have heq' := h𝒲.eq_of_mem hzs hzk2
        revert heq' hks_or; fin_cases k <;> fin_cases ks <;> decide
    obtain ⟨ky, hky⟩ := h𝒲.exists_mem (.inr (.y i))
    obtain ⟨kz, hkz⟩ := h𝒲.exists_mem (.inr (.z i))
    have hky_ko : ky = ko := ((hyz'_in _ (Or.inl rfl) hky).1).resolve_left
      fun h ↦ hnot_ks _ (Or.inl rfl) (h ▸ hky)
    have hkz_ko : kz = ko := ((hyz'_in _ (Or.inr rfl) hkz).1).resolve_left
      fun h ↦ hnot_ks _ (Or.inr rfl) (h ▸ hkz)
    rw [hky_ko] at hky; rw [hkz_ko] at hkz
    obtain ⟨z, hzo, hyz⟩ := h𝒲.exists_adj_mem_of_nontrivial hky
      ⟨.inr (.y i), hky, .inr (.z i), hkz, by simp⟩
    rcases (hyz'_in _ (Or.inl rfl) hky).2 z hyz with hzk | hzk2
    · have heq' := h𝒲.eq_of_mem hzo hzk
      revert heq' hks_or; dsimp only [ko]; fin_cases k <;> fin_cases ks <;> decide
    · have heq' := h𝒲.eq_of_mem hzo hzk2
      revert heq' hks_or; dsimp only [ko]; fin_cases k <;> fin_cases ks <;> decide
  · exact hyz_singleton i (.y i) (.z i) hw_eq (by simp) (by simp)
      (fun _ ↦ c4Cross_yz_only (Or.inl rfl)) (fun _ ↦ c4Cross_yz_only (Or.inr rfl)) trivial rfl
  · exact hyz_singleton i (.z i) (.y i) hw_eq (by simp) (by simp)
      (fun _ ↦ c4Cross_yz_only (Or.inr rfl)) (fun _ ↦ c4Cross_yz_only (Or.inl rfl)) trivial rfl

/-- **Lemma 6** (, `main-arXiv.tex:525-539`): in any nice `C_4`-witness
structure `𝒲` of `G`, all six pairs among `{t, t', f, f'}` lie in distinct witness sets. -/
theorem IsNiceC4WitnessStructure.base_pairwise_diff {N M : ℕ} {app : Fin N → Fin M → Prop}
    {𝒲 : Fin 4 → Set (C4Vert N M)} (hn : IsNiceC4WitnessStructure app 𝒲) :
    let ψ := hn.1.contractionMap
    ψ c4T ≠ ψ c4F' ∧ ψ c4T' ≠ ψ c4F ∧ ψ c4T ≠ ψ c4T' ∧
    ψ c4F ≠ ψ c4F' ∧ ψ c4T ≠ ψ c4F ∧ ψ c4T' ≠ ψ c4F' := by
  have hnot_opp : ∀ k : Fin 4, ¬ (cycleGraph 4).Adj k (k + 2) := fun k ↦ by fin_cases k <;> decide
  have hnot_opp' : ∀ k : Fin 4, ¬ (cycleGraph 4).Adj (k + 2) k := fun k ↦ by fin_cases k <;> decide
  have hne_opp : ∀ k : Fin 4, k + 2 ≠ k := fun k ↦ by fin_cases k <;> decide
  -- 1. `t` and `f'` are in different witness sets (`{t, f'}` dominates `G`).
  have h_tf' : hn.1.contractionMap c4T ≠ hn.1.contractionMap c4F' := by
    intro heq
    set k := hn.1.contractionMap c4T
    have ht : c4T ∈ 𝒲 k := hn.1.mem_contractionMap c4T
    have hf' : c4F' ∈ 𝒲 k := hn.1.contractionMap_eq_iff.mp heq.symm
    have hdom : IsDominatingSet (c4BipGraph app) {c4T, c4F'} := by
      rintro (u | v)
      · cases u
        · exact Or.inl (Or.inl rfl)
        all_goals exact Or.inr ⟨c4F', Or.inr rfl, trivial⟩
      · cases v
        · exact Or.inl (Or.inr rfl)
        all_goals exact Or.inr ⟨c4T, Or.inl rfl, trivial⟩
    have hsub : ({c4T, c4F'} : Set (C4Vert N M)) ⊆ 𝒲 k := by
      rintro _ (rfl | rfl) <;> assumption
    exact hnot_opp k (hdom.adj_of_subset_witness hn.1 hsub (hne_opp k))
  -- 2. `t'` and `f` are in different witness sets (twin clause-vertex argument).
  have h_t'f : hn.1.contractionMap c4T' ≠ hn.1.contractionMap c4F := by
    intro heq
    rcases hn with ⟨h𝒲, _, _, hD', hD⟩
    obtain ⟨k, hk_def⟩ : ∃ k, h𝒲.contractionMap c4T' = k := ⟨_, rfl⟩
    have ht' : c4T' ∈ 𝒲 k := h𝒲.contractionMap_eq_iff.mp hk_def
    have hf : c4F ∈ 𝒲 k := h𝒲.contractionMap_eq_iff.mp (heq.symm.trans hk_def)
    have hno_edge : ∀ w ∈ 𝒲 (k + 2), ¬ (c4BipGraph app).Adj w c4T' ∧
        ¬ (c4BipGraph app).Adj w c4F := fun w hw ↦
      ⟨h𝒲.not_adj_of_not_adj (hne_opp k) (hnot_opp' k) hw ht',
       h𝒲.not_adj_of_not_adj (hne_opp k) (hnot_opp' k) hw hf⟩
    have ht_not : c4T ∉ 𝒲 (k + 2) := fun h ↦ (hno_edge c4T h).1 trivial
    have hf'_not : c4F' ∉ 𝒲 (k + 2) := fun h ↦ (hno_edge c4F' h).2 trivial
    have hnotD : ∀ d : C4HalfVert N M, d.IsTwin → Sum.inl d ∉ 𝒲 (k + 2) := fun d hd hw ↦ by
      obtain ⟨kf, hkf⟩ := h𝒲.exists_mem c4F'
      exact hf'_not (h𝒲.eq_of_mem hw (hD hkf ⟨d, hd, rfl⟩) ▸ hkf)
    have hnotD' : ∀ d : C4HalfVert N M, d.IsTwin → Sum.inr d ∉ 𝒲 (k + 2) := fun d hd hw ↦ by
      obtain ⟨kt, hkt⟩ := h𝒲.exists_mem c4T
      exact ht_not (h𝒲.eq_of_mem hw (hD' hkt ⟨d, hd, rfl⟩) ▸ hkt)
    let cbSet : Set (C4Vert N M) :=
      {w | ∃ j : Fin M, w = .inl (.c j) ∨ w = .inl (.b j) ∨ w = .inr (.c j) ∨ w = .inr (.b j)}
    have hsub : 𝒲 (k + 2) ⊆ cbSet := by
      rintro (u | v) hw
      · have hne := hno_edge (.inl u) hw
        cases u
        · exact (ht_not hw).elim
        · exact ((hne_opp k) (h𝒲.eq_of_mem hw hf)).elim
        · exact (hne.1 trivial).elim
        · exact (hne.1 trivial).elim
        · exact (hne.1 trivial).elim
        · exact ⟨_, Or.inl rfl⟩
        · exact ⟨_, Or.inr (Or.inl rfl)⟩
        · exact (hnotD (.dAux _) trivial hw).elim
        · exact (hnotD (.dC _ _) trivial hw).elim
        · exact (hnotD (.dB _ _) trivial hw).elim
      · have hne := hno_edge (.inr v) hw
        cases v
        · exact (hf'_not hw).elim
        · exact ((hne_opp k) (h𝒲.eq_of_mem hw ht')).elim
        · exact (hne.2 trivial).elim
        · exact (hne.2 trivial).elim
        · exact (hne.2 trivial).elim
        · exact ⟨_, Or.inr (Or.inr (Or.inl rfl))⟩
        · exact ⟨_, Or.inr (Or.inr (Or.inr rfl))⟩
        · exact (hnotD' (.dAux _) trivial hw).elim
        · exact (hnotD' (.dC _ _) trivial hw).elim
        · exact (hnotD' (.dB _ _) trivial hw).elim
    have hind : (c4BipGraph app).IsIndepSet cbSet := by
      rintro _ ⟨j₁, rfl | rfl | rfl | rfl⟩ _ ⟨j₂, rfl | rfl | rfl | rfl⟩ _ hadj <;>
        simp [c4BipGraph, c4Cross] at hadj
    obtain ⟨w, hw_eq⟩ := h𝒲.isSingletonWitnessSet_of_isIndepSet hind hsub
    have hw_cb : w ∈ cbSet := hsub (hw_eq ▸ Set.mem_singleton w)
    -- Helper proving contradiction when `𝒲 (k + 2) = {u}` and `u, u'` share witness-neighborhoods!
    have htwin_contra : ∀ (u u' : C4Vert N M), 𝒲 (k + 2) = {u} → u' ≠ u → u' ≠ c4F →
        (∀ r : Fin 4, (∃ z ∈ 𝒲 r, (c4BipGraph app).Adj u z) →
          ∃ z' ∈ 𝒲 r, (c4BipGraph app).Adj u' z') →
        (∀ z : C4Vert N M, (c4BipGraph app).Adj u' z → ∃ z₀, (c4BipGraph app).Adj u z₀ ∧
          ∀ r, z ∈ 𝒲 r → z₀ ∈ 𝒲 r) → False := by
      intro u u' hsing hne_u hne_f hhit hrev
      have hadj1 : (cycleGraph 4).Adj (k + 2) (k + 1) := by fin_cases k <;> decide
      have hadj3 : (cycleGraph 4).Adj (k + 2) (k + 3) := by fin_cases k <;> decide
      obtain ⟨a₁, ha₁, z₁, hz₁, haz₁⟩ := h𝒲.exists_adj hadj1
      obtain ⟨a₃, ha₃, z₃, hz₃, haz₃⟩ := h𝒲.exists_adj hadj3
      rw [hsing, Set.mem_singleton_iff] at ha₁ ha₃; cases ha₁; cases ha₃
      obtain ⟨z'₁, hz'₁, huz'₁⟩ := hhit (k + 1) ⟨z₁, hz₁, haz₁⟩
      obtain ⟨z'₃, hz'₃, huz'₃⟩ := hhit (k + 3) ⟨z₃, hz₃, haz₃⟩
      obtain ⟨ku', hku'⟩ := h𝒲.exists_mem u'
      have h1 := h𝒲.eq_or_adj_of_adj hku' hz'₁ huz'₁
      have h3 := h𝒲.eq_or_adj_of_adj hku' hz'₃ huz'₃
      have hne2 : ku' ≠ k + 2 := fun h ↦ hne_u (Set.mem_singleton_iff.mp (hsing ▸ h ▸ hku'))
      have hku'_eq : ku' = k := by
        revert h1 h3 hne2; fin_cases k <;> fin_cases ku' <;> decide
      rw [hku'_eq] at hku'
      obtain ⟨z, hzk, hu'z⟩ := h𝒲.exists_adj_mem_of_nontrivial hku' ⟨u', hku', c4F, hf, hne_f⟩
      obtain ⟨z₀, huz₀, hsame⟩ := hrev z hu'z
      exact hnot_opp k ((h𝒲.adj_iff (hne_opp k).symm).mpr
        ⟨z₀, hsame k hzk, u, hsing ▸ Set.mem_singleton u, huz₀.symm⟩)
    obtain ⟨kt, hkt⟩ := h𝒲.exists_mem c4T
    obtain ⟨kf, hkf⟩ := h𝒲.exists_mem c4F'
    have hpair_inl : ∀ (u u' : C4HalfVert N M) (du du' : Fin 3 → C4HalfVert N M),
        (∀ v : C4HalfVert N M, ¬ v.IsTwin → (c4Cross app u v ↔ c4Cross app u' v)) →
        (∀ v : C4HalfVert N M, v.IsTwin → (c4Cross app u v ↔ ∃ p, v = du p)) →
        (∀ v : C4HalfVert N M, v.IsTwin → (c4Cross app u' v ↔ ∃ p, v = du' p)) →
        (∀ p, (du p).IsTwin ∧ (du' p).IsTwin) →
        𝒲 (k + 2) = {.inl u} → u' ≠ u → u' ≠ .aux → False := by
      intro u u' du du' hsame htu htu' htw hsing hne1 hne2
      refine htwin_contra (.inl u) (.inl u') hsing (fun h ↦ hne1 (Sum.inl.inj h))
        (fun h ↦ hne2 (Sum.inl.inj h)) (fun r ⟨z, hzr, huz⟩ ↦ ?_) (fun z hu'z ↦ ?_)
      · rcases z with _ | v; · cases huz
        by_cases hv : v.IsTwin
        · obtain ⟨p, rfl⟩ := (htu v hv).mp huz
          have hr : kt = r := h𝒲.eq_of_mem (hD' hkt ⟨du p, (htw p).1, rfl⟩) hzr
          exact ⟨.inr (du' 0), hr ▸ hD' hkt ⟨du' 0, (htw 0).2, rfl⟩,
            (htu' (du' 0) (htw 0).2).mpr ⟨0, rfl⟩⟩
        · exact ⟨.inr v, hzr, (hsame v hv).mp huz⟩
      · rcases z with _ | v; · cases hu'z
        by_cases hv : v.IsTwin
        · obtain ⟨p, rfl⟩ := (htu' v hv).mp hu'z
          exact ⟨.inr (du 0), (htu (du 0) (htw 0).1).mpr ⟨0, rfl⟩, fun r hzr ↦
            h𝒲.eq_of_mem (hD' hkt ⟨du' p, (htw p).2, rfl⟩) hzr ▸
              hD' hkt ⟨du 0, (htw 0).1, rfl⟩⟩
        · exact ⟨.inr v, (hsame v hv).mpr hu'z, fun _ h ↦ h⟩
    have hpair_inr : ∀ (v v' : C4HalfVert N M) (dv dv' : Fin 3 → C4HalfVert N M),
        (∀ u : C4HalfVert N M, ¬ u.IsTwin → (c4Cross app u v ↔ c4Cross app u v')) →
        (∀ u : C4HalfVert N M, u.IsTwin → (c4Cross app u v ↔ ∃ p, u = dv p)) →
        (∀ u : C4HalfVert N M, u.IsTwin → (c4Cross app u v' ↔ ∃ p, u = dv' p)) →
        (∀ p, (dv p).IsTwin ∧ (dv' p).IsTwin) →
        𝒲 (k + 2) = {.inr v} → v' ≠ v → False := by
      intro v v' dv dv' hsame htv htv' htw hsing hne1
      refine htwin_contra (.inr v) (.inr v') hsing (fun h ↦ hne1 (Sum.inr.inj h))
        (by simp) (fun r ⟨z, hzr, hvz⟩ ↦ ?_) (fun z hv'z ↦ ?_)
      · rcases z with u | _
        · by_cases hu : u.IsTwin
          · obtain ⟨p, rfl⟩ := (htv u hu).mp hvz
            have hr : kf = r := h𝒲.eq_of_mem (hD hkf ⟨dv p, (htw p).1, rfl⟩) hzr
            exact ⟨.inl (dv' 0), hr ▸ hD hkf ⟨dv' 0, (htw 0).2, rfl⟩,
              (htv' (dv' 0) (htw 0).2).mpr ⟨0, rfl⟩⟩
          · exact ⟨.inl u, hzr, (hsame u hu).mp hvz⟩
        · cases hvz
      · rcases z with u | _
        · by_cases hu : u.IsTwin
          · obtain ⟨p, rfl⟩ := (htv' u hu).mp hv'z
            exact ⟨.inl (dv 0), (htv (dv 0) (htw 0).1).mpr ⟨0, rfl⟩, fun r hzr ↦
              h𝒲.eq_of_mem (hD hkf ⟨dv' p, (htw p).2, rfl⟩) hzr ▸
                hD hkf ⟨dv 0, (htw 0).1, rfl⟩⟩
          · exact ⟨.inl u, (hsame u hu).mpr hv'z, fun _ h ↦ h⟩
        · cases hv'z
    rcases hw_cb with ⟨j, rfl | rfl | rfl | rfl⟩
    · exact hpair_inl (.c j) (.b j) (.dC j) (.dB j)
        (fun v hv ↦ by cases v <;> simp [C4HalfVert.IsTwin, c4Cross] at hv ⊢)
        (fun v hv ↦ by cases v <;> simp [C4HalfVert.IsTwin, c4Cross, eq_comm] at hv ⊢)
        (fun v hv ↦ by cases v <;> simp [C4HalfVert.IsTwin, c4Cross, eq_comm] at hv ⊢)
        (fun _ ↦ ⟨trivial, trivial⟩) hw_eq (by simp) (by simp)
    · exact hpair_inl (.b j) (.c j) (.dB j) (.dC j)
        (fun v hv ↦ by cases v <;> simp [C4HalfVert.IsTwin, c4Cross] at hv ⊢)
        (fun v hv ↦ by cases v <;> simp [C4HalfVert.IsTwin, c4Cross, eq_comm] at hv ⊢)
        (fun v hv ↦ by cases v <;> simp [C4HalfVert.IsTwin, c4Cross, eq_comm] at hv ⊢)
        (fun _ ↦ ⟨trivial, trivial⟩) hw_eq (by simp) (by simp)
    · exact hpair_inr (.c j) (.b j) (.dC j) (.dB j)
        (fun u hu ↦ by cases u <;> simp [C4HalfVert.IsTwin, c4Cross] at hu ⊢)
        (fun u hu ↦ by cases u <;> simp [C4HalfVert.IsTwin, c4Cross, eq_comm] at hu ⊢)
        (fun u hu ↦ by cases u <;> simp [C4HalfVert.IsTwin, c4Cross, eq_comm] at hu ⊢)
        (fun _ ↦ ⟨trivial, trivial⟩) hw_eq (by simp)
    · exact hpair_inr (.b j) (.c j) (.dB j) (.dC j)
        (fun u hu ↦ by cases u <;> simp [C4HalfVert.IsTwin, c4Cross] at hu ⊢)
        (fun u hu ↦ by cases u <;> simp [C4HalfVert.IsTwin, c4Cross, eq_comm] at hu ⊢)
        (fun u hu ↦ by cases u <;> simp [C4HalfVert.IsTwin, c4Cross, eq_comm] at hu ⊢)
        (fun _ ↦ ⟨trivial, trivial⟩) hw_eq (by simp)
  -- 3. `t` and `t'` differ (and by `c4DualIso`, `f` and `f'` differ!).
  have h_tt'_gen : ∀ {𝒲' : Fin 4 → Set (C4Vert N M)} (h' : IsNiceC4WitnessStructure app 𝒲'),
      h'.1.contractionMap c4T ≠ h'.1.contractionMap c4T' := by
    intro 𝒲' ⟨h𝒲, hp1, _, _, hD⟩ heq
    obtain ⟨k, hk_def⟩ : ∃ k, h𝒲.contractionMap c4T = k := ⟨_, rfl⟩
    have ht : c4T ∈ 𝒲' k := h𝒲.contractionMap_eq_iff.mp hk_def
    have ht' : c4T' ∈ 𝒲' k := h𝒲.contractionMap_eq_iff.mp (heq.symm.trans hk_def)
    obtain ⟨w, hw⟩ := h𝒲.nonempty (k + 2)
    have hnt : ¬ (c4BipGraph app).Adj w c4T :=
      h𝒲.not_adj_of_not_adj (hne_opp k) (hnot_opp' k) hw ht
    have hnt' : ¬ (c4BipGraph app).Adj w c4T' :=
      h𝒲.not_adj_of_not_adj (hne_opp k) (hnot_opp' k) hw ht'
    have hno_p1 : ∀ {a b : C4Vert N M}, s(a, b) ∈ c4PairFamily N M → a ∈ 𝒲' k → b ∉ 𝒲' (k + 2) :=
      fun hmem ha hb ↦ (hp1 hmem ha hb).elim (fun h ↦ hne_opp k h.symm) (hnot_opp k)
    have hf'_not : c4F' ∉ 𝒲' (k + 2) :=
      hno_p1 (Or.inl (Or.inr (Set.mem_singleton _))) ht'
    have hnotD : ∀ d : C4HalfVert N M, d.IsTwin → Sum.inl d ∉ 𝒲' (k + 2) := fun d hd hwd ↦ by
      obtain ⟨kf, hkf⟩ := h𝒲.exists_mem c4F'
      exact hf'_not (h𝒲.eq_of_mem hwd (hD hkf ⟨d, hd, rfl⟩) ▸ hkf)
    rcases w with u | v
    · cases u
      · exact hne_opp k (h𝒲.eq_of_mem hw ht)
      · exact hno_p1 (Or.inl (Or.inl rfl)) ht hw
      · exact hnt' trivial
      · exact hnt' trivial
      · exact hnt' trivial
      · exact hno_p1 (Or.inr ⟨_, Or.inl rfl⟩) ht hw
      · exact hno_p1 (Or.inr ⟨_, Or.inr (Or.inl rfl)⟩) ht hw
      · exact hnotD (.dAux _) trivial hw
      · exact hnotD (.dC _ _) trivial hw
      · exact hnotD (.dB _ _) trivial hw
    · cases v
      · exact hf'_not hw
      · exact hne_opp k (h𝒲.eq_of_mem hw ht')
      all_goals exact hnt trivial
  have hd := hn.dual
  have hdual_eq : ∀ w : C4Vert N M, hd.1.contractionMap w = hn.1.contractionMap (c4DualIso app w) :=
    fun w ↦ hd.1.contractionMap_eq_iff.mpr (hn.1.mem_contractionMap (c4DualIso app w))
  have h_ff' : hn.1.contractionMap c4F ≠ hn.1.contractionMap c4F' := fun heq ↦
    h_tt'_gen hd (by rw [hdual_eq c4T, hdual_eq c4T']; exact heq.symm)
  have h_t'f' : hn.1.contractionMap c4T' ≠ hn.1.contractionMap c4F' := fun heq ↦
    c4_nice_ne_tf hd (by rw [hdual_eq c4T, hdual_eq c4F]; exact heq.symm)
  exact ⟨h_tf', h_t'f, h_tt'_gen hn, h_ff', c4_nice_ne_tf hn, h_t'f'⟩

/-! ### 3. Section 4.3: Equivalence of `G` and `ψ` (Lemmas 7 and 8) -/

/-- **Lemma 7** (,
`main-arXiv.tex:557-570`): if `ψ` is a yes-instance of Positive NAE-SAT, then `G` is contractible to
`C_4`. -/
theorem c4BipGraph_contractible_of_posNAESat {N M : ℕ} {app : Fin N → Fin M → Prop}
    (hsat : PosNAESatisfiable app) :
    IsContractibleTo (c4BipGraph app) (cycleGraph 4) := by
  obtain ⟨π, hπ⟩ := hsat
  let ΦL : C4HalfVert N M → Fin 4
    | .main => 0
    | .aux => 3
    | .x i | .y i | .z i => if π i then 1 else 2
    | .c _ | .b _ => 3
    | .dAux _ | .dC _ _ | .dB _ _ => 2
  let ΦR : C4HalfVert N M → Fin 4
    | .main => 2
    | .aux => 1
    | .x i | .y i | .z i => if π i then 0 else 3
    | .c _ | .b _ => 1
    | .dAux _ | .dC _ _ | .dB _ _ => 0
  let Φ : C4Vert N M → Fin 4
    | .inl u => ΦL u
    | .inr v => ΦR v
  let hroot : Fin 4 → C4Vert N M
    | 0 => c4T
    | 1 => c4T'
    | 2 => c4F'
    | 3 => c4F
  have hroot_mem : ∀ k : Fin 4, Φ (hroot k) = k := fun k ↦ by fin_cases k <;> rfl
  refine ⟨Φ, (isContractionMap_iff_forall_ne _ _ Φ).mpr
    ⟨fun k ↦ ⟨hroot k, hroot_mem k⟩, fun k ↦ ?_, fun k₁ k₂ hne ↦ ?_⟩⟩
  · rw [connected_iff]
    refine ⟨fun a b ↦ ?_, ⟨⟨hroot k, hroot_mem k⟩⟩⟩
    have hto : ∀ (r : Fin 4) (w : C4Vert N M) (hw : Φ w = r),
        ((c4BipGraph app).induce (Φ ⁻¹' {r})).Reachable ⟨w, hw⟩ ⟨hroot r, hroot_mem r⟩ := by
      have hbadL : ∀ (i : Fin N) (r : Fin 4), r ≠ 1 → r ≠ 2 → (if π i = true then 1 else 2) ≠ r :=
        fun i r h1 h2 ↦ by cases π i <;> [exact h2.symm; exact h1.symm]
      have hbadR : ∀ (i : Fin N) (r : Fin 4), r ≠ 0 → r ≠ 3 → (if π i = true then 0 else 3) ≠ r :=
        fun i r h0 h3 ↦ by cases π i <;> [exact h3.symm; exact h0.symm]
      rintro r (u | v) hw
      · fin_cases r
        · rcases u with _ | _ | i | i | i | _ | _ | _ | _ | _ <;>
            (first | exact .refl _ | exact (hbadL i 0 (by decide) (by decide) hw).elim | cases hw)
        · cases u <;> (first | exact Adj.reachable trivial | cases hw)
        · cases u <;> (first | exact Adj.reachable trivial | cases hw)
        · have hcbL : ∀ (w : C4Vert N M) (hw : Φ w = 3) (j : Fin M),
              (∀ i', app i' j → (c4BipGraph app).Adj w (.inr (.x i'))) →
              ((c4BipGraph app).induce (Φ ⁻¹' {3})).Reachable ⟨w, hw⟩ ⟨c4F, rfl⟩ :=
                fun w hw j ha ↦ by
            obtain ⟨_, ⟨i', hij', hπi'⟩⟩ := hπ j
            have hx' : Φ (.inr (.x i')) = 3 := by simp [Φ, ΦR, hπi']
            have h1 : ((c4BipGraph app).induce (Φ ⁻¹' {3})).Adj ⟨w, hw⟩ ⟨.inr (.x i'), hx'⟩ :=
              ha i' hij'
            exact h1.reachable.trans (Adj.reachable trivial)
          rcases u with _ | _ | i | i | i | j | j | _ | _ | _ <;>
            first | exact .refl _ | exact (hbadL i 3 (by decide) (by decide) hw).elim |
              exact hcbL (.inl (.c j)) rfl j (fun _ h ↦ h) |
              exact hcbL (.inl (.b j)) rfl j (fun _ h ↦ h) | cases hw
      · fin_cases r
        · cases v <;> (first | exact Adj.reachable trivial | cases hw)
        · have hcbR : ∀ (w : C4Vert N M) (hw : Φ w = 1) (j : Fin M),
              (∀ i, app i j → (c4BipGraph app).Adj w (.inl (.x i))) →
              ((c4BipGraph app).induce (Φ ⁻¹' {1})).Reachable ⟨w, hw⟩ ⟨c4T', rfl⟩ :=
                fun w hw j ha ↦ by
            obtain ⟨⟨i, hij, hπi⟩, _⟩ := hπ j
            have hx : Φ (.inl (.x i)) = 1 := by simp [Φ, ΦL, hπi]
            have h1 : ((c4BipGraph app).induce (Φ ⁻¹' {1})).Adj ⟨w, hw⟩ ⟨.inl (.x i), hx⟩ :=
              ha i hij
            exact h1.reachable.trans (Adj.reachable trivial)
          rcases v with _ | _ | i | i | i | j | j | _ | _ | _ <;>
            first | exact .refl _ | exact (hbadR i 1 (by decide) (by decide) hw).elim |
              exact hcbR (.inr (.c j)) rfl j (fun _ h ↦ h) |
              exact hcbR (.inr (.b j)) rfl j (fun _ h ↦ h) | cases hw
        · rcases v with _ | _ | i | i | i | _ | _ | _ | _ | _ <;>
            (first | exact .refl _ | exact (hbadR i 2 (by decide) (by decide) hw).elim | cases hw)
        · cases v <;> (first | exact Adj.reachable trivial | cases hw)
    exact (hto k a.1 a.2).trans (hto k b.1 b.2).symm
  · constructor
    · intro hadj
      have hpair : ∀ r : Fin 4, ∃ a ∈ Φ ⁻¹' {r}, ∃ b ∈ Φ ⁻¹' {r + 1}, (c4BipGraph app).Adj a b := by
        intro r; fin_cases r
        · exact ⟨c4T, rfl, c4T', rfl, trivial⟩
        · exact ⟨c4T', rfl, .inl (.dAux 0), rfl, trivial⟩
        · exact ⟨c4F', rfl, c4F, rfl, trivial⟩
        · exact ⟨c4F, rfl, .inr (.dAux 0), rfl, trivial⟩
      have hdir : k₂ = k₁ + 1 ∨ k₁ = k₂ + 1 := by
        revert hadj; fin_cases k₁ <;> fin_cases k₂ <;> decide
      rcases hdir with rfl | rfl
      · exact hpair k₁
      · obtain ⟨a, ha, b, hb, hab⟩ := hpair k₂
        exact ⟨b, hb, a, ha, hab.symm⟩
    · have hcross : ∀ u v : C4HalfVert N M, c4Cross app u v →
          ΦL u = ΦR v ∨ (cycleGraph 4).Adj (ΦL u) (ΦR v) := by
        intro u v huv
        cases u <;> cases v <;> simp only [c4Cross] at huv <;> try subst huv
        all_goals
          simp only [ΦL, ΦR]
          first | decide | (cases π _ <;> decide)
      rintro ⟨u | v, rfl, u' | v', rfl, hab⟩
      · cases hab
      · exact (hcross u v' hab).resolve_left hne
      · exact ((hcross u' v hab).resolve_left hne.symm).symm
      · cases hab

/-- **Lemma 8** (,
`main-arXiv.tex:579-592`): if `G` is contractible to `C_4`, then `ψ` is a yes-instance of Positive
NAE-SAT. -/
theorem posNAESat_of_c4BipGraph_contractible {N M : ℕ} {app : Fin N → Fin M → Prop}
    (hcon : IsContractibleTo (c4BipGraph app) (cycleGraph 4)) :
    PosNAESatisfiable app := by
  obtain ⟨𝒲, hn⟩ := exists_isNiceC4WitnessStructure hcon
  have ⟨h_tf', h_t'f, h_tt', h_ff', h_tf, h_t'f'⟩ := hn.base_pairwise_diff
  rcases hn with ⟨h𝒲, hp1, _, hD', hD⟩
  let ψ := h𝒲.contractionMap
  let base : Fin 4 → C4Vert N M
    | 0 => c4T
    | 1 => c4T'
    | 2 => c4F'
    | 3 => c4F
  let f : Fin 4 → Fin 4 := fun p ↦ ψ (base p)
  have hf_inj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      first | rfl | exact (h_tt' hab).elim | exact (h_tt' hab.symm).elim |
        exact (h_tf' hab).elim | exact (h_tf' hab.symm).elim |
        exact (h_tf hab).elim | exact (h_tf hab.symm).elim |
        exact (h_t'f' hab).elim | exact (h_t'f' hab.symm).elim |
        exact (h_t'f hab).elim | exact (h_t'f hab.symm).elim |
        exact (h_ff' hab).elim | exact (h_ff' hab.symm).elim
  have hf_adj : ∀ p : Fin 4, (cycleGraph 4).Adj (f p) (f (p + 1)) := by
    intro p; fin_cases p
    · exact h𝒲.isContractionMap.adj_of_adj trivial h_tt'
    · exact (hp1 (Or.inl (Or.inr (Set.mem_singleton _)))
        (h𝒲.mem_contractionMap c4T') (h𝒲.mem_contractionMap c4F')).resolve_left h_t'f'
    · exact h𝒲.isContractionMap.adj_of_adj trivial h_ff'.symm
    · exact ((hp1 (Or.inl (Or.inl rfl))
        (h𝒲.mem_contractionMap c4T) (h𝒲.mem_contractionMap c4F)).resolve_left h_tf).symm
  let aut := cycleGraphAutOfAdj hf_inj hf_adj
  have hΦ : IsContractionMap (c4BipGraph app) (cycleGraph 4) (aut.symm ∘ ψ) :=
    h𝒲.isContractionMap.comp (isContractionMap_of_iso aut.symm)
  set Φ := aut.symm ∘ ψ
  have hbase : ∀ p : Fin 4, Φ (base p) = p := fun p ↦ by
    change aut.symm (f p) = p
    rw [← cycleGraphAutOfAdj_apply hf_inj hf_adj p]
    exact aut.symm_apply_apply p
  have ht0 : Φ c4T = 0 := hbase 0
  have ht'1 : Φ c4T' = 1 := hbase 1
  have hf'2 : Φ c4F' = 2 := hbase 2
  have hf3 : Φ c4F = 3 := hbase 3
  have hD'_0 : ∀ d : C4HalfVert N M, d.IsTwin → Φ (.inr d) = 0 := fun d hd ↦ by
    have : ψ (.inr d) = ψ c4T :=
      h𝒲.contractionMap_eq_iff.mpr (hD' (h𝒲.mem_contractionMap c4T) ⟨d, hd, rfl⟩)
    change aut.symm (ψ (.inr d)) = 0
    rw [this]; exact ht0
  have hD_2 : ∀ d : C4HalfVert N M, d.IsTwin → Φ (.inl d) = 2 := fun d hd ↦ by
    have : ψ (.inl d) = ψ c4F' :=
      h𝒲.contractionMap_eq_iff.mpr (hD (h𝒲.mem_contractionMap c4F') ⟨d, hd, rfl⟩)
    change aut.symm (ψ (.inl d)) = 2
    rw [this]; exact hf'2
  have hp1_Φ : ∀ {u v : C4Vert N M}, s(u, v) ∈ c4PairFamily N M →
      Φ u = Φ v ∨ (cycleGraph 4).Adj (Φ u) (Φ v) := fun hmem ↦
    (hp1 hmem (h𝒲.mem_contractionMap _) (h𝒲.mem_contractionMap _)).imp
      (congrArg aut.symm) (fun h ↦ aut.symm.map_adj_iff.mpr h)
  have hx_mem : ∀ i : Fin N, Φ (.inl (.x i)) = 1 ∨ Φ (.inl (.x i)) = 2 := fun i ↦ by
    have h1 := hΦ.eq_or_adj_of_adj (x := .inl (.x i)) (y := c4T') trivial
    have h2 := hΦ.eq_or_adj_of_adj (x := .inl (.x i)) (y := c4F') trivial
    rw [ht'1] at h1; rw [hf'2] at h2
    revert h1 h2; generalize Φ (.inl (.x i)) = r; fin_cases r <;> decide
  have hx'_mem : ∀ i : Fin N, Φ (.inr (.x i)) = 0 ∨ Φ (.inr (.x i)) = 3 := fun i ↦ by
    have h1 := hΦ.eq_or_adj_of_adj (x := .inr (.x i)) (y := c4T) trivial
    have h2 := hΦ.eq_or_adj_of_adj (x := .inr (.x i)) (y := c4F) trivial
    rw [ht0] at h1; rw [hf3] at h2
    revert h1 h2; generalize Φ (.inr (.x i)) = r; fin_cases r <;> decide
  have hxx' : ∀ i : Fin N, Φ (.inr (.x i)) = 3 → Φ (.inl (.x i)) ≠ 1 := by
    intro i h3 h1
    have hadj := hΦ.eq_or_adj_of_adj (x := .inl (.x i)) (y := .inr (.x i)) rfl
    rw [h1, h3] at hadj; exact absurd hadj (by decide)
  have hW := hΦ.isWitnessStructure_preimage
  refine ⟨fun i ↦ decide (Φ (.inl (.x i)) = 1), fun j ↦ ⟨?_, ?_⟩⟩
  · -- Show `c'_j ∈ W^1`, then find a neighbor `x_i ∈ W^1` with `app i j`.
    have hc' : Φ (.inr (.c j)) = 1 := by
      have h1 := hΦ.eq_or_adj_of_adj (x := .inr (.c j)) (y := c4T) trivial
      have h2 := hp1_Φ (Or.inr ⟨j, Or.inr (Or.inr (Or.inl rfl))⟩)
      rw [ht0] at h1; rw [hf'2] at h2
      have h13 : Φ (.inr (.c j)) = 1 ∨ Φ (.inr (.c j)) = 3 := by
        revert h1 h2; generalize Φ (.inr (.c j)) = r; fin_cases r <;> decide
      refine h13.resolve_right fun h3 ↦ ?_
      obtain ⟨z, hz3, hcz⟩ := hW.exists_adj_mem_of_nontrivial (h := 3) h3
        ⟨.inr (.c j), h3, c4F, hf3, by simp⟩
      rcases z with u | _
      · cases u <;> simp [c4BipGraph, c4Cross] at hcz
        · exact absurd (ht0.symm.trans hz3) (by decide)
        · rename_i i
          rcases hx_mem i with hi | hi <;> exact absurd (hi.symm.trans hz3) (by decide)
        · exact absurd ((hD_2 (.dC _ _) trivial).symm.trans hz3) (by decide)
      · cases hcz
    obtain ⟨z, hz1, hcz⟩ := hW.exists_adj_mem_of_nontrivial (h := 1) hc'
      ⟨.inr (.c j), hc', c4T', ht'1, by simp⟩
    rcases z with u | _
    · cases u <;> simp only [c4BipGraph, c4Cross] at hcz
      · exact absurd (ht0.symm.trans hz1) (by decide)
      · exact ⟨_, hcz, decide_eq_true hz1⟩
      · exact absurd ((hD_2 (.dC _ _) trivial).symm.trans hz1) (by decide)
    · cases hcz
  · -- Show `c_j ∈ W^3`, then find a neighbor `x'_i ∈ W^3` (so `x_i ∉ W^1`) with `app i j`.
    have hc : Φ (.inl (.c j)) = 3 := by
      have h1 := hΦ.eq_or_adj_of_adj (x := .inl (.c j)) (y := c4F') trivial
      have h2 := hp1_Φ (Or.inr ⟨j, Or.inl rfl⟩)
      rw [hf'2] at h1; rw [ht0] at h2
      have h13 : Φ (.inl (.c j)) = 1 ∨ Φ (.inl (.c j)) = 3 := by
        revert h1 h2; generalize Φ (.inl (.c j)) = r; fin_cases r <;> decide
      refine h13.resolve_left fun h1' ↦ ?_
      obtain ⟨z, hz1, hcz⟩ := hW.exists_adj_mem_of_nontrivial (h := 1) h1'
        ⟨.inl (.c j), h1', c4T', ht'1, by simp⟩
      rcases z with _ | v; · cases hcz
      cases v <;> simp [c4BipGraph, c4Cross] at hcz
      · exact absurd (hf'2.symm.trans hz1) (by decide)
      · rename_i i
        rcases hx'_mem i with hi | hi <;> exact absurd (hi.symm.trans hz1) (by decide)
      · exact absurd ((hD'_0 (.dC _ _) trivial).symm.trans hz1) (by decide)
    obtain ⟨z, hz3, hcz⟩ := hW.exists_adj_mem_of_nontrivial (h := 3) hc
      ⟨.inl (.c j), hc, c4F, hf3, by simp⟩
    rcases z with _ | v; · cases hcz
    cases v <;> simp only [c4BipGraph, c4Cross] at hcz
    · exact absurd (hf'2.symm.trans hz3) (by decide)
    · exact ⟨_, hcz, decide_eq_false (hxx' _ hz3)⟩
    · exact absurd ((hD'_0 (.dC _ _) trivial).symm.trans hz3) (by decide)

/-- Combined Section 4 combinatorial equivalence: `c4BipGraph app` is contractible to `C_4` iff
`app` is positive NAE-satisfiable. -/
theorem c4BipGraph_contractible_iff_posNAESat {N M : ℕ} {app : Fin N → Fin M → Prop} :
    IsContractibleTo (c4BipGraph app) (cycleGraph 4) ↔ PosNAESatisfiable app :=
  ⟨posNAESat_of_c4BipGraph_contractible, c4BipGraph_contractible_of_posNAESat⟩

/-! ### 4. Polynomial-Time Reduction and Proof of Theorem 2 -/

private def c4CodeHalf {N M : ℕ} (side : ℕ) : C4HalfVert N M → ℕ
  | .main => Nat.pair side 0
  | .aux => Nat.pair (side + 1) 0
  | .x i => Nat.pair (side + 2) i.1
  | .y i => Nat.pair (side + 3) i.1
  | .z i => Nat.pair (side + 4) i.1
  | .c j => Nat.pair (side + 5) j.1
  | .b j => Nat.pair (side + 6) j.1
  | .dAux p => Nat.pair (side + 7) p.1
  | .dC j p => Nat.pair (side + 8) (Nat.pair j.1 p.1)
  | .dB j p => Nat.pair (side + 9) (Nat.pair j.1 p.1)

private def c4Code {N M : ℕ} : C4Vert N M → ℕ
  | .inl u => c4CodeHalf 0 u
  | .inr v => c4CodeHalf 10 v

private lemma c4CodeHalf_injective {N M : ℕ} (s : ℕ) :
    Function.Injective (c4CodeHalf (N := N) (M := M) s) := by
  have hp : ∀ a b c d : ℕ, Nat.pair a b = Nat.pair c d → a = c ∧ b = d :=
    fun _ _ _ _ h ↦ Nat.pair_eq_pair.mp h
  intro u v heq
  cases u <;> cases v <;>
    (dsimp only [c4CodeHalf] at heq; have ⟨h1, h2⟩ := hp _ _ _ _ heq; try omega)
  · rfl
  · rfl
  · exact congrArg C4HalfVert.x (Fin.ext h2)
  · exact congrArg C4HalfVert.y (Fin.ext h2)
  · exact congrArg C4HalfVert.z (Fin.ext h2)
  · exact congrArg C4HalfVert.c (Fin.ext h2)
  · exact congrArg C4HalfVert.b (Fin.ext h2)
  · exact congrArg C4HalfVert.dAux (Fin.ext h2)
  all_goals (have ⟨hj, hq⟩ := hp _ _ _ _ h2; rw [Fin.ext hj, Fin.ext hq])

private lemma c4Code_injective {N M : ℕ} :
    Function.Injective (c4Code (N := N) (M := M)) := by
  have hdisj : ∀ u v : C4HalfVert N M, c4CodeHalf 0 u ≠ c4CodeHalf 10 v := by
    intro u v heq
    cases u <;> cases v <;>
      (dsimp only [c4CodeHalf] at heq; have := (Nat.pair_eq_pair.mp heq).1; omega)
  rintro (u | v) (u' | v') hab
  · exact congrArg Sum.inl (c4CodeHalf_injective 0 hab)
  · exact (hdisj u v' hab).elim
  · exact (hdisj u' v hab.symm).elim
  · exact congrArg Sum.inr (c4CodeHalf_injective 10 hab)

private def c4HalfVerts (side N M : ℕ) : List ℕ :=
  [Nat.pair side 0, Nat.pair (side + 1) 0] ++
  ((List.range N).flatMap fun i ↦
    [Nat.pair (side + 2) i, Nat.pair (side + 3) i, Nat.pair (side + 4) i]) ++
  ((List.range M).flatMap fun j ↦ [Nat.pair (side + 5) j, Nat.pair (side + 6) j]) ++
  ((List.range 3).map fun p ↦ Nat.pair (side + 7) p) ++
  ((List.range M).flatMap fun j ↦ (List.range 3).flatMap fun p ↦
    [Nat.pair (side + 8) (Nat.pair j p), Nat.pair (side + 9) (Nat.pair j p)])

private def c4BuildVertices (φ : CNF ℕ) : List ℕ :=
  c4HalfVerts 0 φ.distinctVars.length φ.length ++ c4HalfVerts 10 φ.distinctVars.length φ.length

private def c4DirectedHalfEdges (sL sR : ℕ) (φ : CNF ℕ) : List (ℕ × ℕ) :=
  let dv := φ.distinctVars
  let N := dv.length
  let M := φ.length
  [(Nat.pair sL 0, Nat.pair (sR + 1) 0)] ++
  ((List.range N).flatMap fun i ↦
    [Nat.pair sL 0, Nat.pair (sL + 1) 0, Nat.pair (sL + 2) i].flatMap fun u ↦
      [Nat.pair (sR + 2) i, Nat.pair (sR + 3) i, Nat.pair (sR + 4) i].map fun v ↦ (u, v)) ++
  ((List.range M).flatMap fun j ↦
    [(Nat.pair sL 0, Nat.pair (sR + 5) j), (Nat.pair sL 0, Nat.pair (sR + 6) j)]) ++
  (φ.zipIdx.flatMap fun cj ↦
    dv.zipIdx.flatMap fun vi ↦
      if cj.1.any (fun l ↦ decide (l.1 = vi.1)) then
        [(Nat.pair (sL + 2) vi.2, Nat.pair (sR + 5) cj.2),
         (Nat.pair (sL + 2) vi.2, Nat.pair (sR + 6) cj.2)]
      else []) ++
  ((List.range 3).flatMap fun p ↦
    [(Nat.pair sL 0, Nat.pair (sR + 7) p), (Nat.pair (sL + 1) 0, Nat.pair (sR + 7) p)]) ++
  ((List.range M).flatMap fun j ↦ (List.range 3).flatMap fun p ↦
    [(Nat.pair sL 0, Nat.pair (sR + 8) (Nat.pair j p)),
     (Nat.pair (sL + 5) j, Nat.pair (sR + 8) (Nat.pair j p)),
     (Nat.pair sL 0, Nat.pair (sR + 9) (Nat.pair j p)),
     (Nat.pair (sL + 6) j, Nat.pair (sR + 9) (Nat.pair j p))])

private def c4BuildEdges (φ : CNF ℕ) : List (ℕ × ℕ) :=
  c4DirectedHalfEdges 0 10 φ ++ (c4DirectedHalfEdges 10 0 φ).map Prod.swap

/-- Polynomial-time reduction from `PositiveNAESAT` to bipartite `C_4`-Contractibility (Section 4,
`main-arXiv.tex:468-490`). -/
def toBipartiteC4 (φ : CNF ℕ) : Graph :=
  if OneSAT.positiveCheck φ then
    { vertices := c4BuildVertices φ, edges := c4BuildEdges φ }
  else
    { vertices := [], edges := [] }

/-- `toBipartiteC4` is computable in polynomial time under `encCNF` and `encGraph`. -/
@[fun_prop]
theorem computableInPolyTime_toBipartiteC4 :
    ComputableInPolyTime toBipartiteC4 encCNF encGraph := by
  let encF := encList (encList (encPair encNat encBool))
  have : ComputableInPolyTime (CNF.distinctVars (V := ℕ)) encF (encList encNat) :=
    CNF.computableInPolyTime_distinctVars encNat
  have : ComputableInPolyTime (fun p : ℕ × ℕ ↦ Nat.pair p.1 p.2)
      (encPair encUnary encUnary) encNat :=
    unary_to_binary.comp unary_pair
  have : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ ↦ Nat.pair p.1.1 (Nat.pair p.1.2 p.2))
      (encPair (encPair encUnary encUnary) encUnary) encNat :=
    unary_to_binary.comp (by fun_prop)
  have hhalfV : ∀ s : ℕ, ComputableInPolyTime
      (fun φ : CNF ℕ ↦ c4HalfVerts s φ.distinctVars.length φ.length) encF (encList encNat) :=
    fun s ↦ by unfold c4HalfVerts; fun_prop
  have := hhalfV 0
  have := hhalfV 10
  have : ComputableInPolyTime c4BuildVertices encF (encList encNat) := by
    unfold c4BuildVertices; fun_prop
  have hhalfE : ∀ sL sR : ℕ, ComputableInPolyTime (c4DirectedHalfEdges sL sR)
      encF (encList (encPair encNat encNat)) := fun sL sR ↦ by
    unfold c4DirectedHalfEdges; fun_prop
  have := hhalfE 0 10
  have := hhalfE 10 0
  have : ComputableInPolyTime c4BuildEdges encF (encList (encPair encNat encNat)) := by
    unfold c4BuildEdges Prod.swap; fun_prop
  have hpos : ComputableInPolyTime OneSAT.positiveCheck encF encBool :=
    OneSAT.computableInPolyTime_positiveCheck
  have hmain : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ ({ vertices := c4BuildVertices φ, edges := c4BuildEdges φ } : Graph))
      encF encGraph := by
    fun_prop
  unfold toBipartiteC4 encCNF
  exact hpos.ite hmain (.const _)

private lemma mem_c4HalfVerts_iff {side N M n : ℕ} :
    n ∈ c4HalfVerts side N M ↔ ∃ u : C4HalfVert N M, c4CodeHalf side u = n := by
  simp only [c4HalfVerts, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro (((((rfl | rfl) | ⟨i, hi, rfl | rfl | rfl⟩) | ⟨j, hj, rfl | rfl⟩) | ⟨p, hp, rfl⟩) |
        ⟨j, hj, p, hp, rfl | rfl⟩) <;>
      [exact ⟨.main, rfl⟩; exact ⟨.aux, rfl⟩; exact ⟨.x ⟨i, hi⟩, rfl⟩; exact ⟨.y ⟨i, hi⟩, rfl⟩;
       exact ⟨.z ⟨i, hi⟩, rfl⟩; exact ⟨.c ⟨j, hj⟩, rfl⟩; exact ⟨.b ⟨j, hj⟩, rfl⟩;
       exact ⟨.dAux ⟨p, hp⟩, rfl⟩; exact ⟨.dC ⟨j, hj⟩ ⟨p, hp⟩, rfl⟩;
       exact ⟨.dB ⟨j, hj⟩ ⟨p, hp⟩, rfl⟩]
  · rintro ⟨main | aux | i | i | i | j | j | p | ⟨j, p⟩ | ⟨j, p⟩, rfl⟩
    · exact .inl <| .inl <| .inl <| .inl <| .inl rfl
    · exact .inl <| .inl <| .inl <| .inl <| .inr rfl
    · exact .inl <| .inl <| .inl <| .inr ⟨i.1, i.2, .inl rfl⟩
    · exact .inl <| .inl <| .inl <| .inr ⟨i.1, i.2, .inr (.inl rfl)⟩
    · exact .inl <| .inl <| .inl <| .inr ⟨i.1, i.2, .inr (.inr rfl)⟩
    · exact .inl <| .inl <| .inr ⟨j.1, j.2, .inl rfl⟩
    · exact .inl <| .inl <| .inr ⟨j.1, j.2, .inr rfl⟩
    · exact .inl <| .inr ⟨p.1, p.2, rfl⟩
    · exact .inr ⟨j.1, j.2, p.1, p.2, .inl rfl⟩
    · exact .inr ⟨j.1, j.2, p.1, p.2, .inr rfl⟩

private lemma mem_c4DirectedHalfEdges_sound {sL sR : ℕ} {φ : CNF ℕ}
    (hpos : OneSAT.positiveCheck φ = true) {u v : C4HalfVert φ.distinctVars.length φ.length}
    (h : (c4CodeHalf sL u, c4CodeHalf sR v) ∈ c4DirectedHalfEdges sL sR φ) :
    c4Cross (cnfApp φ) u v := by
  have hzip : ∀ {α : Type} {l : List α} {a : α} {i : ℕ},
      (a, i) ∈ l.zipIdx ↔ ∃ h : i < l.length, l[i] = a := fun {_ _ _ _} ↦ by
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff]
  have hchk : ∀ {x y : C4HalfVert φ.distinctVars.length φ.length} {cx cy : ℕ},
      c4CodeHalf sL x = cx → c4CodeHalf sR y = cy →
      (c4CodeHalf sL u, c4CodeHalf sR v) = (cx, cy) →
      c4Cross (cnfApp φ) x y → c4Cross (cnfApp φ) u v := fun hx hy hxy hc ↦ by
    obtain ⟨ha, hb⟩ := Prod.mk.inj hxy
    rw [c4CodeHalf_injective sL (ha.trans hx.symm), c4CodeHalf_injective sR (hb.trans hy.symm)]
    exact hc
  dsimp only [c4DirectedHalfEdges] at h
  simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_map, Prod.exists, hzip] at h
  rcases h with (((((he | ⟨i, hi, _, (rfl | rfl | rfl), _, (rfl | rfl | rfl), he⟩) |
      ⟨j, hj, he | he⟩) | ⟨c, j, ⟨hj, hc_eq⟩, w, i, ⟨hi, hw_eq⟩, hif⟩) |
      ⟨p, hp, he | he⟩) | ⟨j, hj, p, hp, he | he | he | he⟩)
  · exact hchk (x := .main) (y := .aux) rfl rfl he trivial
  · exact hchk (x := .main) (y := .x ⟨i, hi⟩) rfl rfl he.symm trivial
  · exact hchk (x := .main) (y := .y ⟨i, hi⟩) rfl rfl he.symm trivial
  · exact hchk (x := .main) (y := .z ⟨i, hi⟩) rfl rfl he.symm trivial
  · exact hchk (x := .aux) (y := .x ⟨i, hi⟩) rfl rfl he.symm trivial
  · exact hchk (x := .aux) (y := .y ⟨i, hi⟩) rfl rfl he.symm trivial
  · exact hchk (x := .aux) (y := .z ⟨i, hi⟩) rfl rfl he.symm trivial
  · exact hchk (x := .x ⟨i, hi⟩) (y := .x ⟨i, hi⟩) rfl rfl he.symm rfl
  · exact hchk (x := .x ⟨i, hi⟩) (y := .y ⟨i, hi⟩) rfl rfl he.symm rfl
  · exact hchk (x := .x ⟨i, hi⟩) (y := .z ⟨i, hi⟩) rfl rfl he.symm rfl
  · exact hchk (x := .main) (y := .c ⟨j, hj⟩) rfl rfl he trivial
  · exact hchk (x := .main) (y := .b ⟨j, hj⟩) rfl rfl he trivial
  · rw [← hc_eq, ← hw_eq] at hif
    split_ifs at hif with hc
    · have hij := (cnfApp_iff_any hpos ⟨i, hi⟩ ⟨j, hj⟩).mpr hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hif
      rcases hif with he | he
      · exact hchk (x := .x ⟨i, hi⟩) (y := .c ⟨j, hj⟩) rfl rfl he hij
      · exact hchk (x := .x ⟨i, hi⟩) (y := .b ⟨j, hj⟩) rfl rfl he hij
    · cases hif
  · exact hchk (x := .main) (y := .dAux ⟨p, hp⟩) rfl rfl he trivial
  · exact hchk (x := .aux) (y := .dAux ⟨p, hp⟩) rfl rfl he trivial
  · exact hchk (x := .main) (y := .dC ⟨j, hj⟩ ⟨p, hp⟩) rfl rfl he trivial
  · exact hchk (x := .c ⟨j, hj⟩) (y := .dC ⟨j, hj⟩ ⟨p, hp⟩) rfl rfl he rfl
  · exact hchk (x := .main) (y := .dB ⟨j, hj⟩ ⟨p, hp⟩) rfl rfl he trivial
  · exact hchk (x := .b ⟨j, hj⟩) (y := .dB ⟨j, hj⟩ ⟨p, hp⟩) rfl rfl he rfl

private lemma c4DirectedHalfEdges_range {sL sR : ℕ} {φ : CNF ℕ} {a b : ℕ}
    (h : (a, b) ∈ c4DirectedHalfEdges sL sR φ) :
    sL ≤ a.unpair.1 ∧ a.unpair.1 < sL + 10 ∧ sR ≤ b.unpair.1 ∧ b.unpair.1 < sR + 10 := by
  have hp : ∀ {tL vL tR vR : ℕ},
      ((a, b) = (Nat.pair (sL + tL) vL, Nat.pair (sR + tR) vR) ∨
       (Nat.pair (sL + tL) vL, Nat.pair (sR + tR) vR) = (a, b)) → tL < 10 → tR < 10 →
      sL ≤ a.unpair.1 ∧ a.unpair.1 < sL + 10 ∧ sR ≤ b.unpair.1 ∧ b.unpair.1 < sR + 10 := by
    rintro _ _ _ _ (he | he) _ _ <;>
      (obtain ⟨rfl, rfl⟩ := Prod.mk.inj he; simp [Nat.unpair_pair]; omega)
  have hp0 : ∀ {vL tR vR : ℕ},
      ((a, b) = (Nat.pair sL vL, Nat.pair (sR + tR) vR) ∨
       (Nat.pair sL vL, Nat.pair (sR + tR) vR) = (a, b)) → tR < 10 →
      sL ≤ a.unpair.1 ∧ a.unpair.1 < sL + 10 ∧ sR ≤ b.unpair.1 ∧ b.unpair.1 < sR + 10 :=
    fun h hR ↦ hp (tL := 0) (by simpa using h) (by omega) hR
  dsimp only [c4DirectedHalfEdges] at h
  simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_map, Prod.exists] at h
  rcases h with (((((he | ⟨_, _, _, (rfl | rfl | rfl), _, (rfl | rfl | rfl), he⟩) |
      ⟨_, _, he | he⟩) | ⟨_, _, _, _, _, _, hif⟩) | ⟨_, _, he | he⟩) |
      ⟨_, _, _, _, he | he | he | he⟩)
  · exact hp0 (Or.inl he) (by omega)
  any_goals exact hp0 (Or.inr he) (by omega)
  any_goals exact hp (Or.inr he) (by omega) (by omega)
  any_goals exact hp0 (Or.inl he) (by omega)
  any_goals exact hp (Or.inl he) (by omega) (by omega)
  split_ifs at hif
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hif
    exact hif.elim (fun he ↦ hp (Or.inl he) (by omega) (by omega))
      (fun he ↦ hp (Or.inl he) (by omega) (by omega))
  · cases hif

private noncomputable def c4BuildIso {φ : CNF ℕ} (hpos : OneSAT.positiveCheck φ = true) :
    c4BipGraph (cnfApp φ) ≃g
      ({ vertices := c4BuildVertices φ, edges := c4BuildEdges φ } : Graph).induced := by
  have hzip : ∀ {α : Type} {l : List α} {a : α} {i : ℕ},
      (a, i) ∈ l.zipIdx ↔ ∃ h : i < l.length, l[i] = a := fun {_ _ _ _} ↦ by
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff]
  have htag : ∀ (s : ℕ) (u : C4HalfVert φ.distinctVars.length φ.length),
      s ≤ (c4CodeHalf s u).unpair.1 ∧ (c4CodeHalf s u).unpair.1 < s + 10 := by
    intro s u; cases u <;> simp only [c4CodeHalf, Nat.unpair_pair] <;> omega
  have hno_mem : ∀ {a b : ℕ}, (a, b) ∈ c4BuildEdges φ →
      a.unpair.1 < 10 ∧ 10 ≤ b.unpair.1 := by
    intro a b h
    simp only [c4BuildEdges, List.mem_append, List.mem_map, Prod.exists, Prod.swap_prod_mk,
      Prod.mk.injEq] at h
    rcases h with h1 | ⟨x, y, h2, rfl, rfl⟩
    · have hr := c4DirectedHalfEdges_range h1; omega
    · have hr := c4DirectedHalfEdges_range h2; omega
  have hmem_cross : ∀ u v : C4HalfVert φ.distinctVars.length φ.length,
      (c4CodeHalf 0 u, c4CodeHalf 10 v) ∈ c4BuildEdges φ ↔ c4Cross (cnfApp φ) u v := by
    intro u v
    simp only [c4BuildEdges, List.mem_append, List.mem_map, Prod.exists, Prod.swap_prod_mk,
      Prod.mk.injEq]
    constructor
    · rintro (h1 | ⟨x, y, h2, rfl, rfl⟩)
      · exact mem_c4DirectedHalfEdges_sound hpos h1
      · exact (c4Cross_comm v u).mp (mem_c4DirectedHalfEdges_sound hpos h2)
    · intro hc
      have hfwd : ∀ (sL sR : ℕ) (a b : C4HalfVert φ.distinctVars.length φ.length),
          ((a = .main ∧ b = .aux) ∨
           (∃ i, (a = .main ∨ a = .aux ∨ a = .x i) ∧ (b = .x i ∨ b = .y i ∨ b = .z i)) ∨
           (∃ j, a = .main ∧ (b = .c j ∨ b = .b j)) ∨
           (∃ i j, cnfApp φ i j ∧ a = .x i ∧ (b = .c j ∨ b = .b j)) ∨
           (∃ p, (a = .main ∨ a = .aux) ∧ b = .dAux p) ∨
           (∃ j p, ((a = .main ∨ a = .c j) ∧ b = .dC j p) ∨
                   ((a = .main ∨ a = .b j) ∧ b = .dB j p))) →
          (c4CodeHalf sL a, c4CodeHalf sR b) ∈ c4DirectedHalfEdges sL sR φ := by
        intro sL sR a b hcase
        dsimp only [c4DirectedHalfEdges]; simp only [List.mem_append]
        rcases hcase with ⟨rfl, rfl⟩ | ⟨i, ha, hb⟩ | ⟨j, rfl, rfl | rfl⟩ |
            ⟨i, j, hij, rfl, rfl | rfl⟩ | ⟨p, ha, rfl⟩ |
            ⟨j, p, ⟨ha, rfl⟩ | ⟨ha, rfl⟩⟩
        · exact Or.inl <| .inl <| .inl <| .inl <| .inl (List.mem_singleton_self _)
        · refine Or.inl <| .inl <| .inl <| .inl <| .inr (List.mem_flatMap.mpr
            ⟨i.1, List.mem_range.mpr i.2, ?_⟩)
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp [c4CodeHalf]
        · exact Or.inl <| .inl <| .inl <| .inr
            (List.mem_flatMap.mpr ⟨j.1, List.mem_range.mpr j.2, by simp [c4CodeHalf]⟩)
        · exact Or.inl <| .inl <| .inl <| .inr
            (List.mem_flatMap.mpr ⟨j.1, List.mem_range.mpr j.2, by simp [c4CodeHalf]⟩)
        · have hh := (cnfApp_iff_any hpos i j).mp hij
          exact Or.inl <| .inl <| .inr <| List.mem_flatMap.mpr ⟨(φ[j.1], j.1), hzip.mpr ⟨j.2, rfl⟩,
            List.mem_flatMap.mpr ⟨(φ.distinctVars[i.1], i.1), hzip.mpr ⟨i.2, rfl⟩,
              by simp [hh, c4CodeHalf]⟩⟩
        · have hh := (cnfApp_iff_any hpos i j).mp hij
          exact Or.inl <| .inl <| .inr <| List.mem_flatMap.mpr ⟨(φ[j.1], j.1), hzip.mpr ⟨j.2, rfl⟩,
            List.mem_flatMap.mpr ⟨(φ.distinctVars[i.1], i.1), hzip.mpr ⟨i.2, rfl⟩,
              by simp [hh, c4CodeHalf]⟩⟩
        · exact Or.inl <| .inr <| List.mem_flatMap.mpr ⟨p.1, List.mem_range.mpr p.2,
            by rcases ha with rfl | rfl <;> simp [c4CodeHalf]⟩
        · exact Or.inr <| List.mem_flatMap.mpr ⟨j.1, List.mem_range.mpr j.2,
            List.mem_flatMap.mpr ⟨p.1, List.mem_range.mpr p.2,
              by rcases ha with rfl | rfl <;> simp [c4CodeHalf]⟩⟩
        · exact Or.inr <| List.mem_flatMap.mpr ⟨j.1, List.mem_range.mpr j.2,
            List.mem_flatMap.mpr ⟨p.1, List.mem_range.mpr p.2,
              by rcases ha with rfl | rfl <;> simp [c4CodeHalf]⟩⟩
      have hright : ∀ a b : C4HalfVert φ.distinctVars.length φ.length,
          (c4CodeHalf 10 b, c4CodeHalf 0 a) ∈ c4DirectedHalfEdges 10 0 φ →
          (c4CodeHalf 0 a, c4CodeHalf 10 b) ∈ c4DirectedHalfEdges 0 10 φ ∨
            ∃ x y, (x, y) ∈ c4DirectedHalfEdges 10 0 φ ∧ y = c4CodeHalf 0 a ∧ x = c4CodeHalf 10 b :=
        fun a b h ↦ Or.inr ⟨_, _, h, rfl, rfl⟩
      cases u <;> cases v <;> simp only [c4Cross] at hc <;> try subst hc
      · exact Or.inl (hfwd 0 10 _ _ (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inl (hfwd 0 10 _ _ (Or.inr (Or.inl ⟨_, Or.inl rfl, Or.inl rfl⟩)))
      · exact Or.inl (hfwd 0 10 _ _ (Or.inr (Or.inl ⟨_, Or.inl rfl, Or.inr (Or.inl rfl)⟩)))
      · exact Or.inl (hfwd 0 10 _ _ (Or.inr (Or.inl ⟨_, Or.inl rfl, Or.inr (Or.inr rfl)⟩)))
      · exact Or.inl (hfwd 0 10 _ _ (Or.inr (Or.inr (Or.inl ⟨_, rfl, Or.inl rfl⟩))))
      · exact Or.inl (hfwd 0 10 _ _ (Or.inr (Or.inr (Or.inl ⟨_, rfl, Or.inr rfl⟩))))
      · exact Or.inl (hfwd 0 10 _ _ (Or.inr <| .inr <| .inr <| .inr <| .inl ⟨_, .inl rfl, rfl⟩))
      · exact Or.inl (hfwd 0 10 _ _ (Or.inr <| .inr <| .inr <| .inr <| .inr
          ⟨_, _, .inl ⟨.inl rfl, rfl⟩⟩))
      · exact Or.inl (hfwd 0 10 _ _ (Or.inr <| .inr <| .inr <| .inr <| .inr
          ⟨_, _, .inr ⟨.inl rfl, rfl⟩⟩))
      · exact hright _ _ (hfwd 10 0 _ _ (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inl (hfwd 0 10 _ _ (Or.inr (Or.inl ⟨_, Or.inr (Or.inl rfl), Or.inl rfl⟩)))
      · exact Or.inl (hfwd 0 10 _ _ (Or.inr (Or.inl ⟨_, Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩)))
      · exact Or.inl (hfwd 0 10 _ _ (Or.inr (Or.inl ⟨_, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩)))
      · exact Or.inl (hfwd 0 10 _ _ (Or.inr <| .inr <| .inr <| .inr <| .inl ⟨_, .inr rfl, rfl⟩))
      · exact hright _ _ (hfwd 10 0 _ _ (Or.inr (Or.inl ⟨_, Or.inl rfl, Or.inl rfl⟩)))
      · exact hright _ _ (hfwd 10 0 _ _ (Or.inr (Or.inl ⟨_, Or.inr (Or.inl rfl), Or.inl rfl⟩)))
      · exact Or.inl (hfwd 0 10 _ _ (Or.inr (Or.inl ⟨_, Or.inr (Or.inr rfl), Or.inl rfl⟩)))
      · exact Or.inl (hfwd 0 10 _ _ (Or.inr (Or.inl ⟨_, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩)))
      · exact Or.inl (hfwd 0 10 _ _ (Or.inr (Or.inl ⟨_, Or.inr (Or.inr rfl), Or.inr (Or.inr rfl)⟩)))
      · exact Or.inl (hfwd 0 10 _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, hc, rfl, Or.inl rfl⟩)))))
      · exact Or.inl (hfwd 0 10 _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, hc, rfl, Or.inr rfl⟩)))))
      · exact hright _ _ (hfwd 10 0 _ _ (Or.inr <| .inl ⟨_, .inl rfl, .inr (.inl rfl)⟩))
      · exact hright _ _ (hfwd 10 0 _ _ (Or.inr <| .inl ⟨_, .inr (.inl rfl), .inr (.inl rfl)⟩))
      · exact hright _ _ (hfwd 10 0 _ _ (Or.inr <| .inl ⟨_, .inr (.inr rfl), .inr (.inl rfl)⟩))
      · exact hright _ _ (hfwd 10 0 _ _ (Or.inr <| .inl ⟨_, .inl rfl, .inr (.inr rfl)⟩))
      · exact hright _ _ (hfwd 10 0 _ _ (Or.inr <| .inl ⟨_, .inr (.inl rfl), .inr (.inr rfl)⟩))
      · exact hright _ _ (hfwd 10 0 _ _ (Or.inr <| .inl ⟨_, .inr (.inr rfl), .inr (.inr rfl)⟩))
      · exact hright _ _ (hfwd 10 0 _ _ (Or.inr <| .inr <| .inl ⟨_, rfl, .inl rfl⟩))
      · exact hright _ _ (hfwd 10 0 _ _ (Or.inr <| .inr <| .inr <| .inl ⟨_, _, hc, rfl, .inl rfl⟩))
      · exact Or.inl (hfwd 0 10 _ _ (Or.inr <| .inr <| .inr <| .inr <| .inr
          ⟨_, _, .inl ⟨.inr rfl, rfl⟩⟩))
      · exact hright _ _ (hfwd 10 0 _ _ (Or.inr <| .inr <| .inl ⟨_, rfl, .inr rfl⟩))
      · exact hright _ _ (hfwd 10 0 _ _ (Or.inr <| .inr <| .inr <| .inl ⟨_, _, hc, rfl, .inr rfl⟩))
      · exact Or.inl (hfwd 0 10 _ _ (Or.inr <| .inr <| .inr <| .inr <| .inr
          ⟨_, _, .inr ⟨.inr rfl, rfl⟩⟩))
      · exact hright _ _ (hfwd 10 0 _ _ (Or.inr <| .inr <| .inr <| .inr <| .inl ⟨_, .inl rfl, rfl⟩))
      · exact hright _ _ (hfwd 10 0 _ _ (Or.inr <| .inr <| .inr <| .inr <| .inl ⟨_, .inr rfl, rfl⟩))
      · exact hright _ _ (hfwd 10 0 _ _ (.inr <| .inr <| .inr <| .inr <| .inr
          ⟨_, _, .inl ⟨.inl rfl, rfl⟩⟩))
      · exact hright _ _ (hfwd 10 0 _ _ (.inr <| .inr <| .inr <| .inr <| .inr
          ⟨_, _, .inl ⟨.inr rfl, rfl⟩⟩))
      · exact hright _ _ (hfwd 10 0 _ _ (.inr <| .inr <| .inr <| .inr <| .inr
          ⟨_, _, .inr ⟨.inl rfl, rfl⟩⟩))
      · exact hright _ _ (hfwd 10 0 _ _ (.inr <| .inr <| .inr <| .inr <| .inr
          ⟨_, _, .inr ⟨.inr rfl, rfl⟩⟩))
  refine inducedIsoOfCode c4Code c4Code_injective (fun n ↦ ?_) (fun a b ↦ ?_)
  · simp only [c4BuildVertices, List.mem_append, mem_c4HalfVerts_iff]
    exact ⟨fun h ↦ h.elim (fun ⟨u, hu⟩ ↦ ⟨.inl u, hu⟩) (fun ⟨v, hv⟩ ↦ ⟨.inr v, hv⟩),
      fun ⟨w, hw⟩ ↦ by rcases w with u | v <;> [exact Or.inl ⟨u, hw⟩; exact Or.inr ⟨v, hw⟩]⟩
  · rw [Graph.toSimpleGraph_adj]
    rcases a with u | v <;> rcases b with u' | v' <;> dsimp only [c4Code]
    · refine ⟨fun ⟨_, h⟩ ↦ ?_, False.elim⟩
      rcases h with h | h
      · have h1 := (hno_mem h).2; have h2 := (htag 0 u').2; omega
      · have h1 := (hno_mem h).2; have h2 := (htag 0 u).2; omega
    · refine ⟨fun ⟨_, h⟩ ↦ ?_, fun hc ↦ ⟨@c4Code_injective _ _ |>.ne (a₁ := .inl u) (a₂ := .inr v')
        (by simp), Or.inl ((hmem_cross u v').mpr hc)⟩⟩
      rcases h with h | h
      · exact (hmem_cross u v').mp h
      · have h1 := (hno_mem h).1; have h2 := (htag 10 v').1; omega
    · refine ⟨fun ⟨_, h⟩ ↦ ?_, fun hc ↦ ⟨@c4Code_injective _ _ |>.ne (a₁ := .inr v) (a₂ := .inl u')
        (by simp), Or.inr ((hmem_cross u' v).mpr hc)⟩⟩
      rcases h with h | h
      · have h1 := (hno_mem h).1; have h2 := (htag 10 v).1; omega
      · exact (hmem_cross u' v).mp h
    · refine ⟨fun ⟨_, h⟩ ↦ ?_, False.elim⟩
      rcases h with h | h
      · have h1 := (hno_mem h).1; have h2 := (htag 10 v).1; omega
      · have h1 := (hno_mem h).1; have h2 := (htag 10 v').1; omega

/-- Every graph emitted by `toBipartiteC4` is bipartite (`main-arXiv.tex:490`). -/
theorem isBipartite_toBipartiteC4 (φ : CNF ℕ) : (toBipartiteC4 φ).induced.IsBipartite := by
  by_cases hpos : OneSAT.positiveCheck φ = true
  · have hG : toBipartiteC4 φ = { vertices := c4BuildVertices φ, edges := c4BuildEdges φ } := by
      unfold toBipartiteC4; simp [hpos]
    rw [hG]
    have hiso := c4BuildIso hpos
    obtain ⟨c⟩ := isBipartite_c4BipGraph (cnfApp φ)
    exact ⟨Coloring.mk (fun v ↦ c (hiso.symm v))
      fun {_ _} h ↦ c.valid (hiso.symm.map_rel_iff.mpr h)⟩
  · have hG : toBipartiteC4 φ = { vertices := [], edges := [] } := by
      unfold toBipartiteC4; simp [hpos]
    rw [hG]
    exact ⟨Coloring.mk (fun v ↦ (List.not_mem_nil v.2).elim)
      fun {v _} _ ↦ (List.not_mem_nil v.2).elim⟩

/-- Exact reduction correctness: `φ ∈ PositiveNAESAT` iff `(toBipartiteC4 φ).induced` is
contractible to `C_4` (Lemmas 5–8 combined). -/
theorem toBipartiteC4_contractible_iff (φ : CNF ℕ) :
    φ ∈ PositiveNAESAT ↔ IsContractibleTo (toBipartiteC4 φ).induced (cycleGraph 4) := by
  by_cases hpos : OneSAT.positiveCheck φ = true
  · have hG : toBipartiteC4 φ = { vertices := c4BuildVertices φ, edges := c4BuildEdges φ } := by
      unfold toBipartiteC4; simp [hpos]
    rw [hG, ← posNAESatisfiable_cnfApp_iff hpos, ← c4BipGraph_contractible_iff_posNAESat]
    exact isContractibleTo_congr_left (c4BuildIso hpos)
  · have hG : toBipartiteC4 φ = { vertices := [], edges := [] } := by
      unfold toBipartiteC4; simp [hpos]
    rw [hG]
    refine ⟨fun h ↦ (hpos h.1).elim, fun hc ↦ ?_⟩
    obtain ⟨v⟩ := hc.nonempty_iff.mpr ⟨(0 : Fin 4)⟩
    exact (List.not_mem_nil v.2).elim

/-- Polynomial-time many-one reduction from `PositiveNAESAT` to `BipartiteCycleContractibility 4`.
-/
theorem polyTimeReducible_positiveNAESAT_bipartiteC4 :
    PolyTimeReducible encCNF encGraph PositiveNAESAT (BipartiteCycleContractibility 4) :=
  ⟨toBipartiteC4, computableInPolyTime_toBipartiteC4, fun φ ↦
    ⟨fun h ↦ ⟨isBipartite_toBipartiteC4 φ, (toBipartiteC4_contractible_iff φ).mp h⟩,
     fun h ↦ (toBipartiteC4_contractible_iff φ).mpr h.2⟩⟩

/-- **Theorem 2** (, `main-arXiv.tex:255-258`):
`C_4`-Contractibility is `NP`-complete on bipartite graphs. -/
theorem bipartite_c4_contractibility_npComplete :
    NPComplete encGraph (BipartiteCycleContractibility 4) :=
  npComplete_restricted_graphContractibility (KColoring.mem_NP 2) positiveNAESAT_npHard
    computableInPolyTime_toBipartiteC4 isBipartite_toBipartiteC4 toBipartiteC4_contractible_iff

/-- **Theorem 2 (promise formulation)** (,
`main-arXiv.tex:255-258`): `C_4`-Contractibility promised to bipartite inputs lies in `PromiseNP`
and is `PromiseProblem.NPHard`. -/
theorem bipartite_c4_contractibility_promise_npHard :
    bipartiteCycleContractibilityPromise 4 ∈ PromiseNP encGraph ∧
      PromiseProblem.NPHard encGraph (bipartiteCycleContractibilityPromise 4) :=
  ⟨restricted_graphContractibility_mem_PromiseNP _ _,
   promiseNPHard_restricted_graphContractibility positiveNAESAT_npHard
     computableInPolyTime_toBipartiteC4 isBipartite_toBipartiteC4 toBipartiteC4_contractible_iff⟩

/-- Corollary of Theorem 2 (Brouwer–Veldman 1987): unrestricted `C_4`-Contractibility is
`NP`-complete on general graphs. -/
theorem c4_contractibility_npComplete : NPComplete encGraph (CycleContractibility 4) :=
  npComplete_graphContractibility_of_restricted positiveNAESAT_npHard
    computableInPolyTime_toBipartiteC4 toBipartiteC4_contractible_iff

/-- Non-vacuity witness for Theorem 2: concrete non-degenerate bipartite graphs on 3-variable
formulas separating yes- and no-instances of `C_4`-Contractibility. -/
theorem bipartite_c4_nonvacuity_witness :
    let φYes : CNF ℕ := [[(0, true), (1, true), (2, true)]]
    let φNo : CNF ℕ := [[(0, true), (1, true)], [(1, true), (2, true)], [(0, true), (2, true)]]
    toBipartiteC4 φYes ∈ BipartiteCycleContractibility 4 ∧
      (toBipartiteC4 φNo).induced.IsBipartite ∧
      toBipartiteC4 φNo ∉ CycleContractibility 4 := by
  refine ⟨⟨isBipartite_toBipartiteC4 _, (toBipartiteC4_contractible_iff _).mp
      ⟨rfl, fun v ↦ v == 0, by decide⟩⟩,
    isBipartite_toBipartiteC4 _,
    fun hc ↦ ?_⟩
  obtain ⟨_, σ, hσ⟩ := mem_positiveNAESAT_iff.mp ((toBipartiteC4_contractible_iff _).mpr hc)
  have hneq : ∀ {a b : ℕ},
      ((∃ v, (v, true) ∈ [(a, true), (b, true)] ∧ σ v = true) ∧
       (∃ v, (v, true) ∈ [(a, true), (b, true)] ∧ σ v = false)) → σ a ≠ σ b := by
    rintro a b ⟨⟨u, hu, htu⟩, ⟨v, hv, hfv⟩⟩ heq
    simp only [List.mem_cons, Prod.mk.injEq, and_true, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
      exact Bool.false_ne_true (by simp_all)
  have n01 := hneq (hσ [(0, true), (1, true)] (by simp))
  have n12 := hneq (hσ [(1, true), (2, true)] (by simp))
  have n02 := hneq (hσ [(0, true), (2, true)] (by simp))
  revert n01 n12 n02
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> decide

end Papers.arxiv_2206_07358
