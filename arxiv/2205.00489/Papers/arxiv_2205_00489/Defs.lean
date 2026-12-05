module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dominique Désérable, "Arrowhead and Diamond Diameters", arXiv:2205.00489 (v1),
https://arxiv.org/abs/2205.00489. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.Digraph.Cayley
public import PaperLib.Combinatorics.Digraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.ZMod.Basic
public import TauCeti.Data.ZMod.MulCastHom

/-!
# Arrowhead and Diamond Cayley Graphs and Digraphs: Core Definitions

Core definitions for Section 2 of Dominique Désérable, *Arrowhead and Diamond Diameters*
(`arXiv:2205.00489v1`, `ADD_arXiv.tex`), placed strictly inside
`namespace Papers.arxiv_2205_00489` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.
-/

@[expose] public section

namespace Papers.arxiv_2205_00489

/-! ### Vertex group $G_n = \mathbb{Z}_{2^n} \times \mathbb{Z}_{2^n}$ and generators -/

/-- Vertex group $G_n = \mathbb{Z}_{2^n} \times \mathbb{Z}_{2^n}$ of level $n \in \mathbb{N}$. -/
abbrev Vertex (n : ℕ) : Type := ZMod (2 ^ n) × ZMod (2 ^ n)

/-- Generator $s_1 = (-1, -1) \in G_n$. -/
def s1 (n : ℕ) : Vertex n := (-1, -1)

/-- Generator $s_2 = (1, 0) \in G_n$. -/
def s2 (n : ℕ) : Vertex n := (1, 0)

/-- Generator $s_3 = (0, 1) \in G_n$. -/
def s3 (n : ℕ) : Vertex n := (0, 1)

/-- Generator $t_1 = -s_1 = (1, 1) \in G_n$. -/
def t1 (n : ℕ) : Vertex n := (1, 1)

/-- Generator $t_2 = s_2 = (1, 0) \in G_n$. -/
def t2 (n : ℕ) : Vertex n := (1, 0)

/-- Generator $t_3 = s_3 = (0, 1) \in G_n$. -/
def t3 (n : ℕ) : Vertex n := (0, 1)

lemma s1_def (n : ℕ) : s1 n = (-1, -1) := rfl
lemma s2_def (n : ℕ) : s2 n = (1, 0) := rfl
lemma s3_def (n : ℕ) : s3 n = (0, 1) := rfl
lemma t1_def (n : ℕ) : t1 n = (1, 1) := rfl
lemma t2_def (n : ℕ) : t2 n = (1, 0) := rfl
lemma t3_def (n : ℕ) : t3 n = (0, 1) := rfl

@[simp, grind =] lemma s1_fst (n : ℕ) : (s1 n).1 = -1 := rfl
@[simp, grind =] lemma s1_snd (n : ℕ) : (s1 n).2 = -1 := rfl
@[simp, grind =] lemma s2_fst (n : ℕ) : (s2 n).1 = 1 := rfl
@[simp, grind =] lemma s2_snd (n : ℕ) : (s2 n).2 = 0 := rfl
@[simp, grind =] lemma s3_fst (n : ℕ) : (s3 n).1 = 0 := rfl
@[simp, grind =] lemma s3_snd (n : ℕ) : (s3 n).2 = 1 := rfl
@[simp, grind =] lemma t1_fst (n : ℕ) : (t1 n).1 = 1 := rfl
@[simp, grind =] lemma t1_snd (n : ℕ) : (t1 n).2 = 1 := rfl
@[simp, grind =] lemma t2_fst (n : ℕ) : (t2 n).1 = 1 := rfl
@[simp, grind =] lemma t2_snd (n : ℕ) : (t2 n).2 = 0 := rfl
@[simp, grind =] lemma t3_fst (n : ℕ) : (t3 n).1 = 0 := rfl
@[simp, grind =] lemma t3_snd (n : ℕ) : (t3 n).2 = 1 := rfl

/-- Directed arrowhead generating set $S^+ = \{s_1, s_2, s_3\} \subseteq G_n$. -/
def arrowheadGenPos (n : ℕ) : Set (Vertex n) := {s1 n, s2 n, s3 n}

/-- Inverse arrowhead generating set $S^- = \{-s_1, -s_2, -s_3\} \subseteq G_n$. -/
def arrowheadGenNeg (n : ℕ) : Set (Vertex n) := {-s1 n, -s2 n, -s3 n}

/-- Undirected arrowhead generating set $S = S^+ \cup S^- \subseteq G_n$. -/
def arrowheadGen (n : ℕ) : Set (Vertex n) := arrowheadGenPos n ∪ arrowheadGenNeg n

/-- Directed diamond generating set $T^+ = \{t_1, t_2, t_3\} \subseteq G_n$. -/
def diamondGenPos (n : ℕ) : Set (Vertex n) := {t1 n, t2 n, t3 n}

/-- Inverse diamond generating set $T^- = \{-t_1, -t_2, -t_3\} \subseteq G_n$. -/
def diamondGenNeg (n : ℕ) : Set (Vertex n) := {-t1 n, -t2 n, -t3 n}

/-- Undirected diamond generating set $T = T^+ \cup T^- \subseteq G_n$. -/
def diamondGen (n : ℕ) : Set (Vertex n) := diamondGenPos n ∪ diamondGenNeg n

lemma arrowheadGenPos_def (n : ℕ) : arrowheadGenPos n = {s1 n, s2 n, s3 n} := rfl
lemma arrowheadGenNeg_def (n : ℕ) : arrowheadGenNeg n = {-s1 n, -s2 n, -s3 n} := rfl
lemma arrowheadGen_def (n : ℕ) : arrowheadGen n = arrowheadGenPos n ∪ arrowheadGenNeg n := rfl
lemma diamondGenPos_def (n : ℕ) : diamondGenPos n = {t1 n, t2 n, t3 n} := rfl
lemma diamondGenNeg_def (n : ℕ) : diamondGenNeg n = {-t1 n, -t2 n, -t3 n} := rfl
lemma diamondGen_def (n : ℕ) : diamondGen n = diamondGenPos n ∪ diamondGenNeg n := rfl

@[simp, grind =] lemma mem_arrowheadGenPos {n : ℕ} {v : Vertex n} :
    v ∈ arrowheadGenPos n ↔ v = (-1, -1) ∨ v = (1, 0) ∨ v = (0, 1) := by
  simp [arrowheadGenPos, s1, s2, s3]

@[simp, grind =] lemma mem_arrowheadGenNeg {n : ℕ} {v : Vertex n} :
    v ∈ arrowheadGenNeg n ↔ v = (1, 1) ∨ v = (-1, 0) ∨ v = (0, -1) := by
  simp [arrowheadGenNeg, s1, s2, s3]

@[simp, grind =] lemma mem_diamondGenPos {n : ℕ} {v : Vertex n} :
    v ∈ diamondGenPos n ↔ v = (1, 1) ∨ v = (1, 0) ∨ v = (0, 1) := by
  simp [diamondGenPos, t1, t2, t3]

@[simp, grind =] lemma mem_diamondGenNeg {n : ℕ} {v : Vertex n} :
    v ∈ diamondGenNeg n ↔ v = (-1, -1) ∨ v = (-1, 0) ∨ v = (0, -1) := by
  simp [diamondGenNeg, t1, t2, t3]

@[simp, grind =] lemma mem_arrowheadGen {n : ℕ} {v : Vertex n} :
    v ∈ arrowheadGen n ↔
      v = (-1, -1) ∨ v = (1, 0) ∨ v = (0, 1) ∨ v = (1, 1) ∨ v = (-1, 0) ∨ v = (0, -1) := by
  simp only [arrowheadGen, Set.mem_union, mem_arrowheadGenPos, mem_arrowheadGenNeg]
  tauto

/-! ### Arrowhead and diamond Cayley digraphs and graphs -/

/-- The directed arrowhead Cayley digraph $\overrightarrow{\mathcal{AT}}_n = \Gamma(G_n, S^+)$,
realized via `Digraph.cayley` on `Multiplicative (Vertex n)`. -/
def arrowheadDigraph (n : ℕ) : Digraph (Vertex n) where
  Adj u v := (Digraph.cayley (Multiplicative (Vertex n))
    (Multiplicative.ofAdd '' arrowheadGenPos n)).Adj
      (Multiplicative.ofAdd u) (Multiplicative.ofAdd v)

/-- The directed diamond Cayley digraph $\overrightarrow{\mathcal{DT}}_n = \Gamma(G_n, T^+)$,
realized via `Digraph.cayley` on `Multiplicative (Vertex n)`. -/
def diamondDigraph (n : ℕ) : Digraph (Vertex n) where
  Adj u v := (Digraph.cayley (Multiplicative (Vertex n))
    (Multiplicative.ofAdd '' diamondGenPos n)).Adj
      (Multiplicative.ofAdd u) (Multiplicative.ofAdd v)

/-- The undirected arrowhead Cayley graph $\mathcal{AT}_n = \Gamma(G_n, S)$. -/
def arrowheadGraph (n : ℕ) : SimpleGraph (Vertex n) :=
  SimpleGraph.addCayley (arrowheadGen n)

/-- The undirected diamond Cayley graph $\mathcal{DT}_n = \Gamma(G_n, T)$. -/
def diamondGraph (n : ℕ) : SimpleGraph (Vertex n) :=
  SimpleGraph.addCayley (diamondGen n)

/-- The common undirected torus graph $\mathcal{T}_n = \mathcal{AT}_n = \mathcal{DT}_n$. -/
def torusGraph (n : ℕ) : SimpleGraph (Vertex n) :=
  arrowheadGraph n

lemma arrowheadDigraph_def (n : ℕ) : arrowheadDigraph n =
    ⟨fun u v ↦ (Digraph.cayley (Multiplicative (Vertex n))
      (Multiplicative.ofAdd '' arrowheadGenPos n)).Adj
        (Multiplicative.ofAdd u) (Multiplicative.ofAdd v)⟩ := rfl

lemma diamondDigraph_def (n : ℕ) : diamondDigraph n =
    ⟨fun u v ↦ (Digraph.cayley (Multiplicative (Vertex n))
      (Multiplicative.ofAdd '' diamondGenPos n)).Adj
        (Multiplicative.ofAdd u) (Multiplicative.ofAdd v)⟩ := rfl

lemma arrowheadGraph_def (n : ℕ) :
    arrowheadGraph n = SimpleGraph.addCayley (arrowheadGen n) := rfl

lemma diamondGraph_def (n : ℕ) :
    diamondGraph n = SimpleGraph.addCayley (diamondGen n) := rfl

lemma torusGraph_def (n : ℕ) : torusGraph n = arrowheadGraph n := rfl

@[simp, grind =] theorem arrowheadDigraph_adj {n : ℕ} (u v : Vertex n) :
    (arrowheadDigraph n).Adj u v ↔ v - u ∈ arrowheadGenPos n := by
  change (Digraph.cayley (Multiplicative (Vertex n))
    (Multiplicative.ofAdd '' arrowheadGenPos n)).Adj
      (Multiplicative.ofAdd u) (Multiplicative.ofAdd v) ↔ _
  rw [Digraph.cayley_adj, Set.mem_image]
  refine ⟨fun ⟨s, hs, h⟩ ↦ ?_, fun h ↦ ⟨v - u, h, by simp [sub_eq_neg_add]⟩⟩
  have h' : s = v - u := by simpa [sub_eq_neg_add] using congrArg Multiplicative.toAdd h
  exact h' ▸ hs

@[simp, grind =] theorem diamondDigraph_adj {n : ℕ} (u v : Vertex n) :
    (diamondDigraph n).Adj u v ↔ v - u ∈ diamondGenPos n := by
  change (Digraph.cayley (Multiplicative (Vertex n))
    (Multiplicative.ofAdd '' diamondGenPos n)).Adj
      (Multiplicative.ofAdd u) (Multiplicative.ofAdd v) ↔ _
  rw [Digraph.cayley_adj, Set.mem_image]
  refine ⟨fun ⟨s, hs, h⟩ ↦ ?_, fun h ↦ ⟨v - u, h, by simp [sub_eq_neg_add]⟩⟩
  have h' : s = v - u := by simpa [sub_eq_neg_add] using congrArg Multiplicative.toAdd h
  exact h' ▸ hs

/-! ### Recursive subgroups $G_{n,k}$ and dilation embeddings -/

/-- The dilation embedding $G_{n-k} \hookrightarrow G_n$, $(x, y) \mapsto (2^k x, 2^k y)$,
constructed from `ZMod.mulCastHom`. -/
def dilationHom (n k : ℕ) (hk : k ≤ n) : Vertex (n - k) →+ Vertex n :=
  AddMonoidHom.prodMap
    (ZMod.mulCastHom (2 ^ k) (by rw [← pow_add, Nat.sub_add_cancel hk]))
    (ZMod.mulCastHom (2 ^ k) (by rw [← pow_add, Nat.sub_add_cancel hk]))

@[simp] lemma dilationHom_fst {n k : ℕ} (hk : k ≤ n) (v : Vertex (n - k)) :
    (dilationHom n k hk v).1 = (v.1.cast : ZMod (2 ^ n)) * (2 ^ k : ℕ) := by
  simp [dilationHom, ZMod.mulCastHom_apply]

@[simp] lemma dilationHom_snd {n k : ℕ} (hk : k ≤ n) (v : Vertex (n - k)) :
    (dilationHom n k hk v).2 = (v.2.cast : ZMod (2 ^ n)) * (2 ^ k : ℕ) := by
  simp [dilationHom, ZMod.mulCastHom_apply]

@[simp] theorem dilationHom_natCast {n k : ℕ} (hk : k ≤ n) (x y : ℕ) :
    dilationHom n k hk ((x : ZMod (2 ^ (n - k))), (y : ZMod (2 ^ (n - k)))) =
      ((x : ZMod (2 ^ n)) * (2 ^ k : ℕ), (y : ZMod (2 ^ n)) * (2 ^ k : ℕ)) := by
  have hcast : ∀ m : ℕ, ZMod.mulCastHom (2 ^ k) (by rw [← pow_add, Nat.sub_add_cancel hk])
      (m : ZMod (2 ^ (n - k))) = (m : ZMod (2 ^ n)) * ((2 ^ k : ℕ) : ZMod (2 ^ n)) :=
    fun m ↦ by simpa using
      ZMod.mulCastHom_intCast (2 ^ k) (by rw [← pow_add, Nat.sub_add_cancel hk]) (m : ℤ)
  ext <;> simp [dilationHom, hcast]

theorem dilationHom_fst_val {n k : ℕ} (hk : k ≤ n) (v : Vertex (n - k)) :
    (dilationHom n k hk v).1.val = 2 ^ k * v.1.val := by
  rw [dilationHom_fst, ZMod.cast_eq_val, ← Nat.cast_mul, mul_comm v.1.val,
    ZMod.val_natCast_mul_val (by rw [← pow_add, Nat.sub_add_cancel hk]) v.1]

theorem dilationHom_snd_val {n k : ℕ} (hk : k ≤ n) (v : Vertex (n - k)) :
    (dilationHom n k hk v).2.val = 2 ^ k * v.2.val := by
  rw [dilationHom_snd, ZMod.cast_eq_val, ← Nat.cast_mul, mul_comm v.2.val,
    ZMod.val_natCast_mul_val (by rw [← pow_add, Nat.sub_add_cancel hk]) v.2]

/-- Injectivity of the dilation homomorphism $G_{n-k} \hookrightarrow G_n$. -/
theorem dilationHom_injective {n k : ℕ} (hk : k ≤ n) :
    Function.Injective (dilationHom n k hk) := by
  have hinj := ZMod.mulCastHom_injective (2 ^ k) (by rw [← pow_add, Nat.sub_add_cancel hk])
    (Nat.two_pow_pos k).ne'
  intro u v huv
  ext <;> [exact hinj (congrArg Prod.fst huv); exact hinj (congrArg Prod.snd huv)]

/-- The dilation subgroup $G_{n,k} = 2^k \cdot G_{n-k} \le G_n$. -/
def dilationSubgroup (n k : ℕ) (hk : k ≤ n) : AddSubgroup (Vertex n) :=
  (dilationHom n k hk).range

lemma dilationSubgroup_def (n k : ℕ) (hk : k ≤ n) :
    dilationSubgroup n k hk = (dilationHom n k hk).range := rfl

@[simp, grind =] lemma mem_dilationSubgroup {n k : ℕ} (hk : k ≤ n) {v : Vertex n} :
    v ∈ dilationSubgroup n k hk ↔ ∃ u : Vertex (n - k), dilationHom n k hk u = v := Iff.rfl

/-- The dilated generating set $2^k S^+ \subseteq G_{n,k}$. -/
def dilationArrowheadGenPos (n k : ℕ) (hk : k ≤ n) : Set (dilationSubgroup n k hk) :=
  (fun u ↦ ⟨dilationHom n k hk u, ⟨u, rfl⟩⟩) '' arrowheadGenPos (n - k)

/-- The dilated generating set $2^k T^+ \subseteq G_{n,k}$. -/
def dilationDiamondGenPos (n k : ℕ) (hk : k ≤ n) : Set (dilationSubgroup n k hk) :=
  (fun u ↦ ⟨dilationHom n k hk u, ⟨u, rfl⟩⟩) '' diamondGenPos (n - k)

/-- The dilated undirected generating set $2^k S \subseteq G_{n,k}$. -/
def dilationArrowheadGen (n k : ℕ) (hk : k ≤ n) : Set (dilationSubgroup n k hk) :=
  (fun u ↦ ⟨dilationHom n k hk u, ⟨u, rfl⟩⟩) '' arrowheadGen (n - k)

lemma dilationArrowheadGenPos_def (n k : ℕ) (hk : k ≤ n) :
    dilationArrowheadGenPos n k hk =
      (fun u ↦ ⟨dilationHom n k hk u, ⟨u, rfl⟩⟩) '' arrowheadGenPos (n - k) := rfl

lemma dilationDiamondGenPos_def (n k : ℕ) (hk : k ≤ n) :
    dilationDiamondGenPos n k hk =
      (fun u ↦ ⟨dilationHom n k hk u, ⟨u, rfl⟩⟩) '' diamondGenPos (n - k) := rfl

lemma dilationArrowheadGen_def (n k : ℕ) (hk : k ≤ n) :
    dilationArrowheadGen n k hk =
      (fun u ↦ ⟨dilationHom n k hk u, ⟨u, rfl⟩⟩) '' arrowheadGen (n - k) := rfl

/-- The Cayley digraph $\overrightarrow{\mathcal{AT}}_{n,k} = \Gamma(G_{n,k}, 2^k S^+)$. -/
def dilationArrowheadDigraph (n k : ℕ) (hk : k ≤ n) :
    Digraph (dilationSubgroup n k hk) where
  Adj u v := (Digraph.cayley (Multiplicative (dilationSubgroup n k hk))
    (Multiplicative.ofAdd '' dilationArrowheadGenPos n k hk)).Adj
      (Multiplicative.ofAdd u) (Multiplicative.ofAdd v)

/-- The Cayley digraph $\overrightarrow{\mathcal{DT}}_{n,k} = \Gamma(G_{n,k}, 2^k T^+)$. -/
def dilationDiamondDigraph (n k : ℕ) (hk : k ≤ n) :
    Digraph (dilationSubgroup n k hk) where
  Adj u v := (Digraph.cayley (Multiplicative (dilationSubgroup n k hk))
    (Multiplicative.ofAdd '' dilationDiamondGenPos n k hk)).Adj
      (Multiplicative.ofAdd u) (Multiplicative.ofAdd v)

/-- The undirected Cayley graph $\mathcal{T}_{n,k} = \Gamma(G_{n,k}, 2^k S)$. -/
def dilationTorusGraph (n k : ℕ) (hk : k ≤ n) :
    SimpleGraph (dilationSubgroup n k hk) :=
  SimpleGraph.addCayley (dilationArrowheadGen n k hk)

lemma dilationArrowheadDigraph_def (n k : ℕ) (hk : k ≤ n) :
    dilationArrowheadDigraph n k hk =
      ⟨fun u v ↦ (Digraph.cayley (Multiplicative (dilationSubgroup n k hk))
        (Multiplicative.ofAdd '' dilationArrowheadGenPos n k hk)).Adj
          (Multiplicative.ofAdd u) (Multiplicative.ofAdd v)⟩ := rfl

lemma dilationDiamondDigraph_def (n k : ℕ) (hk : k ≤ n) :
    dilationDiamondDigraph n k hk =
      ⟨fun u v ↦ (Digraph.cayley (Multiplicative (dilationSubgroup n k hk))
        (Multiplicative.ofAdd '' dilationDiamondGenPos n k hk)).Adj
          (Multiplicative.ofAdd u) (Multiplicative.ofAdd v)⟩ := rfl

lemma dilationTorusGraph_def (n k : ℕ) (hk : k ≤ n) :
    dilationTorusGraph n k hk = SimpleGraph.addCayley (dilationArrowheadGen n k hk) := rfl

/-! ### Antipodal vertices and antipodal sets -/

/-- Antipodal vertices viewed from $(0, 0)$ in $\mathcal{T}_n$. -/
def torusAntipodals (n : ℕ) : Set (Vertex n) :=
  {v : Vertex n | (torusGraph n).dist 0 v = (torusGraph n).diam}

/-- Antipodal vertices viewed from $(0, 0)$ in $\overrightarrow{\mathcal{AT}}_n$. -/
def arrowheadAntipodals (n : ℕ) : Set (Vertex n) :=
  {v : Vertex n | (arrowheadDigraph n).dist 0 v = (arrowheadDigraph n).diam}

/-- Antipodal vertices viewed from $(0, 0)$ in $\overrightarrow{\mathcal{DT}}_n$. -/
def diamondAntipodals (n : ℕ) : Set (Vertex n) :=
  {v : Vertex n | (diamondDigraph n).dist 0 v = (diamondDigraph n).diam}

lemma torusAntipodals_def (n : ℕ) :
    torusAntipodals n = {v : Vertex n | (torusGraph n).dist 0 v = (torusGraph n).diam} := rfl

lemma arrowheadAntipodals_def (n : ℕ) :
    arrowheadAntipodals n =
      {v : Vertex n | (arrowheadDigraph n).dist 0 v = (arrowheadDigraph n).diam} := rfl

lemma diamondAntipodals_def (n : ℕ) :
    diamondAntipodals n =
      {v : Vertex n | (diamondDigraph n).dist 0 v = (diamondDigraph n).diam} := rfl

@[simp, grind =] lemma mem_torusAntipodals {n : ℕ} {v : Vertex n} :
    v ∈ torusAntipodals n ↔ (torusGraph n).dist 0 v = (torusGraph n).diam := Iff.rfl

@[simp, grind =] lemma mem_arrowheadAntipodals {n : ℕ} {v : Vertex n} :
    v ∈ arrowheadAntipodals n ↔ (arrowheadDigraph n).dist 0 v = (arrowheadDigraph n).diam := Iff.rfl

@[simp, grind =] lemma mem_diamondAntipodals {n : ℕ} {v : Vertex n} :
    v ∈ diamondAntipodals n ↔ (diamondDigraph n).dist 0 v = (diamondDigraph n).diam := Iff.rfl

end Papers.arxiv_2205_00489
