module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shuya Chiba and Michitaka Furuya,
"Ramsey-type problems on induced covers and induced partitions toward the Gyárfás–Sumner
conjecture", arXiv:2205.14466 (v2; Journal of Graph Theory, 2024,
https://doi.org/10.1002/jgt.23124), https://arxiv.org/abs/2205.14466. Original paper copyright (c)
2022–2024 Shuya Chiba and Michitaka Furuya, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2205_14466.ForbiddenGraphs

/-!
# Path-Type Graphs `H^{(1)}_{m,n}`–`H^{(5)}_{m,n}` and Lower Bounds (`arXiv:2205.14466`)

Definitions and connectedness of the five path-chain graphs $H^{(1)}_{m,n}$–$H^{(5)}_{m,n}$,
the induced SP-cover and SP-partition lower bounds of Lemma 4.2 (`\label{lem-nec-pathtype}`), and
the small connected induced-subgraph embedding theorems (`A ⊴ H^{(i)}_{n,n} → A ⊴ F^{(i)}_n` for
`|V(A)| ≤ n`) proved entirely under standard Lean axioms for the formalization of Chiba–Furuya
(`arXiv:2205.14466v2`).

## Main declarations

* **Graphs $H^{(1)}_{m,n}$–$H^{(5)}_{m,n}$ and connectedness**:
  `graphH1`, `graphH2`, `graphH3`, `graphH4`, `graphH5`,
  `connected_graphH1`, `connected_graphH2`, `connected_graphH3`, `connected_graphH4`,
  `connected_graphH5`.
* **Path-type lower bounds (`\label{lem-nec-pathtype}`)**:
  `inspc_graphH1_ge`, `inspc_graphH1_ge_ceil`, `inspc_graphH2_ge`, `inspc_graphH2_ge_ceil`,
  `inspc_graphH3_ge`, `inspp_graphH4_ge`, `inspp_graphH5_ge`.
* **Small connected induced-subgraph embeddings (`\label{sec-proof}`)**:
  `isIndContained_graphF1_of_isIndContained_graphH1`,
  `isIndContained_graphF2_of_isIndContained_graphH2`,
  `isIndContained_graphF3_of_isIndContained_graphH3`,
  `isIndContained_graphF4_of_isIndContained_graphH4`,
  `isIndContained_graphF5_of_isIndContained_graphH5`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2205.14466v2`):
* `\label{sec-nec}`: `graphH1`–`graphH5` and connectedness.
* `\label{lem-nec-pathtype}`: `inspc_graphH1_ge`, `inspc_graphH1_ge_ceil`, `inspc_graphH2_ge`,
  `inspc_graphH2_ge_ceil`, `inspc_graphH3_ge`, `inspp_graphH4_ge`, `inspp_graphH5_ge`.
* `\label{sec-proof}`: `isIndContained_graphF1_of_isIndContained_graphH1`–
  `isIndContained_graphF5_of_isIndContained_graphH5`.
-/

@[expose] public section

namespace Papers.arxiv_2205_14466

open SimpleGraph

/-! ### 1. Graphs $H^{(1)}_{m,n}$–$H^{(5)}_{m,n}$ and Connectedness -/

section GraphDefs

/-- Path-chain graph $H^{(1)}_{m,n}$: `m` disjoint `n`-paths $Q_1,\dots,Q_m$ together with
connector vertices `v_i = (i, false)` and pendant leaves `w_i = (i, true)` (`1 ≤ i ≤ m - 1`)
with edges `v_i w_i`, `v_i u^{(n)}_i`, and `v_i u^{(1)}_{i+1}`. -/
def graphH1 (m n : ℕ) : SimpleGraph ((Fin m × Fin n) ⊕ (Fin (m - 1) × Bool)) where
  Adj u v := match u, v with
    | .inl (i₁, k₁), .inl (i₂, k₂) => i₁ = i₂ ∧ (k₁.val + 1 = k₂.val ∨ k₂.val + 1 = k₁.val)
    | .inl (i', k'), .inr (i, false) | .inr (i, false), .inl (i', k') =>
        (i'.val = i.val ∧ k'.val + 1 = n) ∨ (i'.val = i.val + 1 ∧ k'.val = 0)
    | .inr (i₁, b₁), .inr (i₂, b₂) => i₁ = i₂ ∧ b₁ ≠ b₂
    | _, _ => False
  symm := ⟨fun u v _ ↦ by
    rcases u with ⟨_, _⟩ | ⟨_, _ | _⟩ <;> rcases v with ⟨_, _⟩ | ⟨_, _ | _⟩ <;>
      simp_all [eq_comm, or_comm]⟩
  loopless := ⟨fun u h ↦ by rcases u with ⟨_, _⟩ | ⟨_, _ | _⟩ <;> simp at h⟩

@[simp] lemma graphH1_adj_inl_inl (m n : ℕ) (p q : Fin m × Fin n) :
    (graphH1 m n).Adj (.inl p) (.inl q) ↔
      p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val) := by simp [graphH1]

@[simp] lemma graphH1_adj_inl_inr (m n : ℕ) (p : Fin m × Fin n) (q : Fin (m - 1) × Bool) :
    (graphH1 m n).Adj (.inl p) (.inr q) ↔ q.2 = false ∧ ((p.1.val = q.1.val ∧ p.2.val + 1 = n) ∨
      (p.1.val = q.1.val + 1 ∧ p.2.val = 0)) := by rcases q with ⟨_, _ | _⟩ <;> simp [graphH1]

@[simp] lemma graphH1_adj_inr_inl (m n : ℕ) (q : Fin (m - 1) × Bool) (p : Fin m × Fin n) :
    (graphH1 m n).Adj (.inr q) (.inl p) ↔ q.2 = false ∧ ((p.1.val = q.1.val ∧ p.2.val + 1 = n) ∨
      (p.1.val = q.1.val + 1 ∧ p.2.val = 0)) := ((graphH1 m n).adj_comm _ _).trans (by simp)

@[simp] lemma graphH1_adj_inr_inr (m n : ℕ) (p q : Fin (m - 1) × Bool) :
    (graphH1 m n).Adj (.inr p) (.inr q) ↔ p.1 = q.1 ∧ p.2 ≠ q.2 := by simp [graphH1]

/-- Path-chain graph $H^{(2)}_{m,n}$: `m` disjoint `n`-paths $Q_1,\dots,Q_m$ together with
vertices `v_i` (`1 ≤ i ≤ m - 1`) forming triangles `v_i u^{(n)}_i u^{(1)}_{i+1}`. -/
def graphH2 (m n : ℕ) : SimpleGraph ((Fin m × Fin n) ⊕ Fin (m - 1)) where
  Adj u v := match u, v with
    | .inl (i₁, k₁), .inl (i₂, k₂) =>
        (i₁ = i₂ ∧ (k₁.val + 1 = k₂.val ∨ k₂.val + 1 = k₁.val)) ∨
        (i₁.val + 1 = i₂.val ∧ k₁.val + 1 = n ∧ k₂.val = 0) ∨
        (i₂.val + 1 = i₁.val ∧ k₂.val + 1 = n ∧ k₁.val = 0)
    | .inl (i', k'), .inr i | .inr i, .inl (i', k') =>
        (i'.val = i.val ∧ k'.val + 1 = n) ∨ (i'.val = i.val + 1 ∧ k'.val = 0)
    | .inr _, .inr _ => False
  symm := ⟨fun u v _ ↦ by
    rcases u with ⟨_, _⟩ | _ <;> rcases v with ⟨_, _⟩ | _ <;> simp_all [eq_comm]; tauto⟩
  loopless := ⟨fun u h ↦ by rcases u with ⟨_, _⟩ | _ <;> simp at h⟩

@[simp] lemma graphH2_adj_inl_inl (m n : ℕ) (p q : Fin m × Fin n) :
    (graphH2 m n).Adj (.inl p) (.inl q) ↔ (p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨
      q.2.val + 1 = p.2.val)) ∨ (p.1.val + 1 = q.1.val ∧ p.2.val + 1 = n ∧ q.2.val = 0) ∨
      (q.1.val + 1 = p.1.val ∧ q.2.val + 1 = n ∧ p.2.val = 0) := by simp [graphH2]

@[simp] lemma graphH2_adj_inl_inr (m n : ℕ) (p : Fin m × Fin n) (i : Fin (m - 1)) :
    (graphH2 m n).Adj (.inl p) (.inr i) ↔
      (p.1.val = i.val ∧ p.2.val + 1 = n) ∨ (p.1.val = i.val + 1 ∧ p.2.val = 0) := by simp [graphH2]

@[simp] lemma graphH2_adj_inr_inl (m n : ℕ) (i : Fin (m - 1)) (p : Fin m × Fin n) :
    (graphH2 m n).Adj (.inr i) (.inl p) ↔ (p.1.val = i.val ∧ p.2.val + 1 = n) ∨
      (p.1.val = i.val + 1 ∧ p.2.val = 0) := ((graphH2 m n).adj_comm _ _).trans (by simp)

@[simp] lemma not_graphH2_adj_inr_inr (m n : ℕ) (i₁ i₂ : Fin (m - 1)) :
    ¬ (graphH2 m n).Adj (.inr i₁) (.inr i₂) := by simp [graphH2]

/-- Path-chain graph $H^{(3)}_{m,n}$: `m` disjoint `n`-paths $Q_1,\dots,Q_m$ together with `m`
non-adjacent connectors `v_{i,j}` (`1 ≤ i ≤ m - 1, 1 ≤ j ≤ m`) joined to `u^{(n)}_i` and
`u^{(1)}_{i+1}`. -/
def graphH3 (m n : ℕ) : SimpleGraph ((Fin m × Fin n) ⊕ (Fin (m - 1) × Fin m)) where
  Adj u v := match u, v with
    | .inl (i₁, k₁), .inl (i₂, k₂) => i₁ = i₂ ∧ (k₁.val + 1 = k₂.val ∨ k₂.val + 1 = k₁.val)
    | .inl (i', k'), .inr (i, _) | .inr (i, _), .inl (i', k') =>
        (i'.val = i.val ∧ k'.val + 1 = n) ∨ (i'.val = i.val + 1 ∧ k'.val = 0)
    | .inr _, .inr _ => False
  symm := ⟨fun u v _ ↦ by
    rcases u with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases v with ⟨_, _⟩ | ⟨_, _⟩ <;> simp_all [eq_comm, or_comm]⟩
  loopless := ⟨fun u h ↦ by rcases u with ⟨_, _⟩ | ⟨_, _⟩ <;> simp at h⟩

@[simp] lemma graphH3_adj_inl_inl (m n : ℕ) (p q : Fin m × Fin n) :
    (graphH3 m n).Adj (.inl p) (.inl q) ↔
      p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val) := by simp [graphH3]

@[simp] lemma graphH3_adj_inl_inr (m n : ℕ) (p : Fin m × Fin n) (q : Fin (m - 1) × Fin m) :
    (graphH3 m n).Adj (.inl p) (.inr q) ↔ (p.1.val = q.1.val ∧ p.2.val + 1 = n) ∨
      (p.1.val = q.1.val + 1 ∧ p.2.val = 0) := by simp [graphH3]

@[simp] lemma graphH3_adj_inr_inl (m n : ℕ) (q : Fin (m - 1) × Fin m) (p : Fin m × Fin n) :
    (graphH3 m n).Adj (.inr q) (.inl p) ↔ (p.1.val = q.1.val ∧ p.2.val + 1 = n) ∨
      (p.1.val = q.1.val + 1 ∧ p.2.val = 0) := ((graphH3 m n).adj_comm _ _).trans (by simp)

@[simp] lemma not_graphH3_adj_inr_inr (m n : ℕ) (p q : Fin (m - 1) × Fin m) :
    ¬ (graphH3 m n).Adj (.inr p) (.inr q) := by simp [graphH3]

/-- Path-chain graph $H^{(4)}_{m,n}$: `m` disjoint `n`-paths $Q_1,\dots,Q_m$ together with two
non-adjacent connectors `v_{i,1}, v_{i,2}` (`1 ≤ i ≤ m - 1`) joined to `u^{(n)}_i` and
`u^{(1)}_{i+1}`. -/
def graphH4 (m n : ℕ) : SimpleGraph ((Fin m × Fin n) ⊕ (Fin (m - 1) × Fin 2)) where
  Adj u v := match u, v with
    | .inl (i₁, k₁), .inl (i₂, k₂) => i₁ = i₂ ∧ (k₁.val + 1 = k₂.val ∨ k₂.val + 1 = k₁.val)
    | .inl (i', k'), .inr (i, _) | .inr (i, _), .inl (i', k') =>
        (i'.val = i.val ∧ k'.val + 1 = n) ∨ (i'.val = i.val + 1 ∧ k'.val = 0)
    | .inr _, .inr _ => False
  symm := ⟨fun u v _ ↦ by
    rcases u with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases v with ⟨_, _⟩ | ⟨_, _⟩ <;> simp_all [eq_comm, or_comm]⟩
  loopless := ⟨fun u h ↦ by rcases u with ⟨_, _⟩ | ⟨_, _⟩ <;> simp at h⟩

@[simp] lemma graphH4_adj_inl_inl (m n : ℕ) (p q : Fin m × Fin n) :
    (graphH4 m n).Adj (.inl p) (.inl q) ↔
      p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val) := by simp [graphH4]

@[simp] lemma graphH4_adj_inl_inr (m n : ℕ) (p : Fin m × Fin n) (q : Fin (m - 1) × Fin 2) :
    (graphH4 m n).Adj (.inl p) (.inr q) ↔ (p.1.val = q.1.val ∧ p.2.val + 1 = n) ∨
      (p.1.val = q.1.val + 1 ∧ p.2.val = 0) := by simp [graphH4]

@[simp] lemma graphH4_adj_inr_inl (m n : ℕ) (q : Fin (m - 1) × Fin 2) (p : Fin m × Fin n) :
    (graphH4 m n).Adj (.inr q) (.inl p) ↔ (p.1.val = q.1.val ∧ p.2.val + 1 = n) ∨
      (p.1.val = q.1.val + 1 ∧ p.2.val = 0) := ((graphH4 m n).adj_comm _ _).trans (by simp)

@[simp] lemma not_graphH4_adj_inr_inr (m n : ℕ) (p q : Fin (m - 1) × Fin 2) :
    ¬ (graphH4 m n).Adj (.inr p) (.inr q) := by simp [graphH4]

/-- Path-chain graph $H^{(5)}_{m,n}$: obtained from $H^{(4)}_{m,n}$ by adding the edges
`v_{i,1} v_{i,2}` (`1 ≤ i ≤ m - 1`). -/
def graphH5 (m n : ℕ) : SimpleGraph ((Fin m × Fin n) ⊕ (Fin (m - 1) × Fin 2)) where
  Adj u v := match u, v with
    | .inl (i₁, k₁), .inl (i₂, k₂) => i₁ = i₂ ∧ (k₁.val + 1 = k₂.val ∨ k₂.val + 1 = k₁.val)
    | .inl (i', k'), .inr (i, _) | .inr (i, _), .inl (i', k') =>
        (i'.val = i.val ∧ k'.val + 1 = n) ∨ (i'.val = i.val + 1 ∧ k'.val = 0)
    | .inr (i₁, j₁), .inr (i₂, j₂) => i₁ = i₂ ∧ j₁ ≠ j₂
  symm := ⟨fun u v _ ↦ by
    rcases u with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases v with ⟨_, _⟩ | ⟨_, _⟩ <;> simp_all [eq_comm, or_comm]⟩
  loopless := ⟨fun u h ↦ by rcases u with ⟨_, _⟩ | ⟨_, _⟩ <;> simp at h⟩

@[simp] lemma graphH5_adj_inl_inl (m n : ℕ) (p q : Fin m × Fin n) :
    (graphH5 m n).Adj (.inl p) (.inl q) ↔
      p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val) := by simp [graphH5]

@[simp] lemma graphH5_adj_inl_inr (m n : ℕ) (p : Fin m × Fin n) (q : Fin (m - 1) × Fin 2) :
    (graphH5 m n).Adj (.inl p) (.inr q) ↔ (p.1.val = q.1.val ∧ p.2.val + 1 = n) ∨
      (p.1.val = q.1.val + 1 ∧ p.2.val = 0) := by simp [graphH5]

@[simp] lemma graphH5_adj_inr_inl (m n : ℕ) (q : Fin (m - 1) × Fin 2) (p : Fin m × Fin n) :
    (graphH5 m n).Adj (.inr q) (.inl p) ↔ (p.1.val = q.1.val ∧ p.2.val + 1 = n) ∨
      (p.1.val = q.1.val + 1 ∧ p.2.val = 0) := ((graphH5 m n).adj_comm _ _).trans (by simp)

@[simp] lemma graphH5_adj_inr_inr (m n : ℕ) (p q : Fin (m - 1) × Fin 2) :
    (graphH5 m n).Adj (.inr p) (.inr q) ↔ p.1 = q.1 ∧ p.2 ≠ q.2 := by simp [graphH5]

private lemma connected_path_chain {m n : ℕ} {C : Type*}
    {G : SimpleGraph ((Fin m × Fin n) ⊕ C)} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hQ : ∀ (i : Fin m) (k : ℕ) (hk : k + 1 < n),
      G.Adj (.inl (i, ⟨k, by omega⟩)) (.inl (i, ⟨k + 1, hk⟩)))
    (hbridge : ∀ (i : ℕ) (hi : i + 1 < m),
      G.Reachable (.inl (⟨i, by omega⟩, ⟨n - 1, by omega⟩)) (.inl (⟨i + 1, hi⟩, ⟨0, hn⟩)))
    (hconnC : ∀ c : C, ∃ v : Fin m × Fin n, G.Reachable (.inl v) (.inr c)) : G.Connected := by
  let root : (Fin m × Fin n) ⊕ C := .inl (⟨0, hm⟩, ⟨0, hn⟩)
  have hQ_reach : ∀ (i : Fin m) (k : Fin n), G.Reachable (.inl (i, ⟨0, hn⟩)) (.inl (i, k)) := by
    intro i ⟨k, hk⟩; induction k with
    | zero => exact Reachable.rfl
    | succ k ih => exact (ih (by omega)).trans (Adj.reachable (hQ i k hk))
  have hrow : ∀ i : Fin m, G.Reachable root (.inl (i, ⟨0, hn⟩)) := by
    rintro ⟨i, hi⟩; induction i with
    | zero => exact Reachable.rfl
    | succ i ih =>
      exact (ih (by omega)).trans ((hQ_reach ⟨i, by omega⟩ ⟨n - 1, by omega⟩).trans (hbridge i hi))
  have hinl : ∀ p, G.Reachable root (.inl p) := fun ⟨i, k⟩ ↦ (hrow i).trans (hQ_reach i k)
  have hall : ∀ u, G.Reachable root u := fun
    | .inl p => hinl p | .inr c => let ⟨v, hv⟩ := hconnC c; (hinl v).trans hv
  exact @Connected.mk _ G (fun u v ↦ (hall u).symm.trans (hall v)) ⟨root⟩

private lemma connected_path_chain_blk {m n : ℕ} {K : Type*} (k₀ : Fin (m - 1) → K)
    {G : SimpleGraph ((Fin m × Fin n) ⊕ (Fin (m - 1) × K))} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hQ : ∀ (i : Fin m) (k : ℕ) (hk : k + 1 < n),
      G.Adj (.inl (i, ⟨k, by omega⟩)) (.inl (i, ⟨k + 1, hk⟩)))
    (hlr : ∀ (p : Fin m × Fin n) (c : Fin (m - 1) × K),
      (p.1.val = c.1.val ∧ p.2.val + 1 = n) ∨ (p.1.val = c.1.val + 1 ∧ p.2.val = 0) →
      G.Adj (.inl p) (.inr c)) : G.Connected :=
  connected_path_chain hm hn hQ
    (fun i hi ↦ (Adj.reachable (hlr (⟨i, by omega⟩, ⟨n - 1, by omega⟩)
        (⟨i, by omega⟩, k₀ ⟨i, by omega⟩) (Or.inl ⟨rfl, Nat.sub_add_cancel hn⟩))).trans
      (Adj.reachable (hlr (⟨i + 1, hi⟩, ⟨0, hn⟩)
        (⟨i, by omega⟩, k₀ ⟨i, by omega⟩) (Or.inr ⟨rfl, rfl⟩)).symm))
    (fun ⟨i, j⟩ ↦ ⟨(⟨i.val, by omega⟩, ⟨n - 1, by omega⟩), Adj.reachable
      (hlr (⟨i.val, by omega⟩, ⟨n - 1, by omega⟩) (i, j) (Or.inl ⟨rfl, Nat.sub_add_cancel hn⟩))⟩)

/-- Connectedness of `graphH1 m n` for `1 ≤ m` and `1 ≤ n`. -/
theorem connected_graphH1 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) : (graphH1 m n).Connected := by
  have hadj : ∀ i : Fin (m - 1),
      (graphH1 m n).Adj (.inl (⟨i.val, by omega⟩, ⟨n - 1, by omega⟩)) (.inr (i, false)) :=
    fun i ↦ by simp; omega
  refine connected_path_chain hm hn (fun _ _ _ ↦ by simp [Nat.add_comm])
    (fun i hi ↦ (Adj.reachable (hadj ⟨i, by omega⟩)).trans (Adj.reachable (by simp))) ?_
  rintro ⟨i, _ | _⟩ <;> [exact ⟨_, Adj.reachable (hadj i)⟩;
    exact ⟨_, (Adj.reachable (hadj i)).trans (Adj.reachable (by simp))⟩]

/-- Connectedness of `graphH2 m n` for `1 ≤ m` and `1 ≤ n`. -/
theorem connected_graphH2 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) : (graphH2 m n).Connected :=
  connected_path_chain hm hn (fun _ _ _ ↦ by simp) (fun _ _ ↦ Adj.reachable (by simp; omega))
    (fun i ↦ ⟨(⟨i.val, by omega⟩, ⟨n - 1, by omega⟩), Adj.reachable (by simp; omega)⟩)

/-- Connectedness of `graphH3 m n` for `1 ≤ m` and `1 ≤ n`. -/
theorem connected_graphH3 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) : (graphH3 m n).Connected :=
  connected_path_chain_blk (fun _ ↦ ⟨0, hm⟩) hm hn (fun _ _ _ ↦ by simp) (fun _ _ h ↦ by simpa)

/-- Connectedness of `graphH4 m n` for `1 ≤ m` and `1 ≤ n`. -/
theorem connected_graphH4 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) : (graphH4 m n).Connected :=
  connected_path_chain_blk (fun _ ↦ 0) hm hn (fun _ _ _ ↦ by simp) (fun _ _ h ↦ by simpa)

/-- Connectedness of `graphH5 m n` for `1 ≤ m` and `1 ≤ n`. -/
theorem connected_graphH5 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) : (graphH5 m n).Connected :=
  connected_path_chain_blk (fun _ ↦ 0) hm hn (fun _ _ _ ↦ by simp) (fun _ _ h ↦ by simpa)

end GraphDefs

/-! ### 2. Shared Path-Chain Coordinate, Counting, and Star/Path Helpers -/

section Helpers

private lemma card_le_mul_card_of_cover {α V : Type*} [Fintype α]
    (fam : Finset (Set V)) (f : α → V) (d : ℕ) (hcov : ∀ a : α, ∃ S ∈ fam, f a ∈ S)
    (hbd : ∀ S ∈ fam, ({a : α | f a ∈ S}).ncard ≤ d) : Fintype.card α ≤ fam.card * d := by
  classical
  have hsub : (Finset.univ : Finset α) ⊆ fam.biUnion fun S ↦ Finset.univ.filter (f · ∈ S) :=
    fun a _ ↦ let ⟨S, hS, haS⟩ := hcov a
      Finset.mem_biUnion.mpr ⟨S, hS, Finset.mem_filter.mpr ⟨Finset.mem_univ a, haS⟩⟩
  calc Fintype.card α ≤ (fam.biUnion fun S ↦ Finset.univ.filter (f · ∈ S)).card :=
        (Finset.card_univ (α := α)).symm ▸ Finset.card_le_card hsub
    _ ≤ ∑ S ∈ fam, (Finset.univ.filter (f · ∈ S)).card := Finset.card_biUnion_le
    _ ≤ ∑ _S ∈ fam, d := Finset.sum_le_sum fun S hS ↦ by
        rw [← Set.ncard_coe_finset]; simpa [Finset.coe_filter] using hbd S hS
    _ = fam.card * d := by simp

private lemma ncard_le_of_injective_fin {α : Type*} {s : Set α} {d : ℕ}
    (f : s → Fin d) (hf : Function.Injective f) : s.ncard ≤ d := by
  simpa [Set.ncard_def] using Nat.card_le_card_of_injective f hf

private lemma ncard_le_one_of_subsingleton {α : Type*} {s : Set α} (hs : s.Subsingleton) :
    s.ncard ≤ 1 := ncard_le_of_injective_fin (fun _ ↦ 0) fun x y _ ↦ Subtype.ext (hs x.2 y.2)

private lemma walk_length_le_two_of_isInducedStarSet {V : Type*} {G : SimpleGraph V}
    {S : Set V} (hS : IsInducedStarSet G S) {u v : V} (hu : u ∈ S) (hv : v ∈ S) :
    ∃ p : G.Walk u v, p.length ≤ 2 := by
  obtain ⟨k, ⟨e⟩⟩ := hS
  by_cases huv : u = v; · subst huv; exact ⟨.nil, by simp⟩
  have hc : ∀ x (hx : x ∈ S), (∃ i, e ⟨x, hx⟩ = some i) → G.Adj x (e.symm none).1 :=
    fun x hx ⟨i, hi⟩ ↦ (e.map_adj_iff (v := ⟨x, hx⟩) (w := e.symm none)).mp
      (by rw [hi, e.apply_symm_apply]; exact optionStarGraph_adj_some_none k i)
  rcases hu' : e ⟨u, hu⟩ with _ | i <;> rcases hv' : e ⟨v, hv⟩ with _ | j
  · exact absurd (congrArg Subtype.val (e.injective (hu'.trans hv'.symm))) huv
  · have hu0 : (e.symm none).1 = u := congrArg Subtype.val (e.symm_apply_eq.mpr hu'.symm)
    exact ⟨Walk.cons (hu0 ▸ (hc v hv ⟨j, hv'⟩).symm) .nil, by simp⟩
  · have hv0 : (e.symm none).1 = v := congrArg Subtype.val (e.symm_apply_eq.mpr hv'.symm)
    exact ⟨Walk.cons (hv0 ▸ hc u hu ⟨i, hu'⟩) .nil, by simp⟩
  · exact ⟨Walk.cons (hc u hu ⟨i, hu'⟩) (Walk.cons (hc v hv ⟨j, hv'⟩).symm .nil), by simp⟩

private lemma ncard_le_two_of_isInducedPathSet_of_clique_nbrs {α V : Type*}
    {G : SimpleGraph V} {S : Set V} (hS : IsInducedPathSet G S) (f : α → V)
    (hf : Function.Injective f)
    (hcl : ∀ a : α, ∀ x y : V, G.Adj (f a) x → G.Adj (f a) y → x ≠ y → G.Adj x y) :
    ({a : α | f a ∈ S}).ncard ≤ 2 := by
  obtain ⟨k, _, ⟨e⟩⟩ := hS
  have hend : ∀ a : α, (ha : f a ∈ S) →
      (e ⟨f a, ha⟩).val = 0 ∨ (e ⟨f a, ha⟩).val + 1 = k := fun a ha ↦ by
    by_contra hnot; let m := e ⟨f a, ha⟩
    let m₁ : Fin k := ⟨m.val - 1, by omega⟩; let m₂ : Fin k := ⟨m.val + 1, by omega⟩
    have hgu : ∀ m' : Fin k, (m'.val + 1 = m.val ∨ m.val + 1 = m'.val) →
        G.Adj (f a) (e.symm m').1 := fun m' hm' ↦
      (e.map_adj_iff (v := ⟨f a, ha⟩) (w := e.symm m')).mp
        (by rw [e.apply_symm_apply, pathGraph_adj]; exact hm'.symm)
    have hne12 : (e.symm m₁).1 ≠ (e.symm m₂).1 := fun heq ↦ by
      have := congrArg Fin.val (e.symm.injective (Subtype.ext heq)); dsimp [m₁, m₂] at this; omega
    have hadj12 := e.symm.map_adj_iff.mp
      (hcl a _ _ (hgu m₁ (Or.inl (by dsimp [m₁]; omega))) (hgu m₂ (Or.inr rfl)) hne12)
    rw [pathGraph_adj] at hadj12; dsimp [m₁, m₂] at hadj12; omega
  refine ncard_le_of_injective_fin (fun x ↦ if (e ⟨f x.1, x.2⟩).val = 0 then 0 else 1)
    fun x y hxy ↦ ?_
  have hx := hend x.1 x.2; have hy := hend y.1 y.2
  have hval : (e ⟨f x.1, x.2⟩).val = (e ⟨f y.1, y.2⟩).val := by
    dsimp at hxy; split_ifs at hxy <;> simp_all; omega
  exact Subtype.ext (hf (congrArg Subtype.val (e.injective (Fin.ext hval))))

private lemma clawFree_of_nbrs {V : Type*} {G : SimpleGraph V}
    (h : ∀ c : V, (∃ a b : V, ∀ x, G.Adj c x → x = a ∨ x = b) ∨
      (∃ a b d : V, G.Adj b d ∧ ∀ x, G.Adj c x → x = a ∨ x = b ∨ x = d)) :
    ∀ c x₁ x₂ x₃ : V, G.Adj c x₁ → G.Adj c x₂ → G.Adj c x₃ →
      x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ → G.Adj x₁ x₂ ∨ G.Adj x₁ x₃ ∨ G.Adj x₂ x₃ := by
  intro c x₁ x₂ x₃ h1 h2 h3 h12 h13 h23
  rcases h c with ⟨a, b, hab⟩ | ⟨a, b, d, hbd, habd⟩
  · rcases hab x₁ h1 with rfl | rfl <;> rcases hab x₂ h2 with rfl | rfl <;>
      rcases hab x₃ h3 with rfl | rfl <;> contradiction
  · rcases habd x₁ h1 with rfl | rfl | rfl <;> rcases habd x₂ h2 with rfl | rfl | rfl <;>
      rcases habd x₃ h3 with rfl | rfl | rfl <;>
      first
      | contradiction | exact Or.inl hbd | exact Or.inl hbd.symm
      | exact Or.inr (Or.inl hbd) | exact Or.inr (Or.inl hbd.symm)
      | exact Or.inr (Or.inr hbd) | exact Or.inr (Or.inr hbd.symm)

private lemma isInducedPathSet_of_isInducedSPSet_of_clawFree {V : Type*} {G : SimpleGraph V}
    {S : Set V} (hcf : ∀ c x₁ x₂ x₃ : V, G.Adj c x₁ → G.Adj c x₂ → G.Adj c x₃ →
      x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ → G.Adj x₁ x₂ ∨ G.Adj x₁ x₃ ∨ G.Adj x₂ x₃)
    (hS : IsInducedSPSet G S) : IsInducedPathSet G S := by
  rcases hS with ⟨k, ⟨e⟩⟩ | hpath
  · rcases k with _ | _ | _ | k
    · exact ⟨1, le_rfl, ⟨e.trans ⟨⟨fun _ ↦ 0, fun _ ↦ none, fun | none => rfl | some i => i.elim0,
        fun _ ↦ Subsingleton.elim _ _⟩, fun {a b} ↦ by rcases a with _ | i <;>
          [rcases b with _ | j <;> [simp; exact j.elim0]; exact i.elim0]⟩⟩⟩
    · exact ⟨2, by omega, ⟨e.trans ⟨⟨fun | none => 0 | some _ => 1,
        fun | ⟨0, _⟩ => none | ⟨1, _⟩ => some 0,
        fun | none => rfl | some i => by simp [Fin.eq_zero i],
        by rintro ⟨_ | _ | k, hk⟩ <;> [rfl; rfl; omega]⟩,
        by rintro (_ | ⟨_ | i, hi⟩) (_ | ⟨_ | j, hj⟩) <;>
          first | omega | (simp; done) | simp [pathGraph_adj]⟩⟩⟩
    · exact ⟨3, by omega, ⟨e.trans ⟨⟨fun | none => 1 | some ⟨0, _⟩ => 0 | some ⟨1, _⟩ => 2,
        fun | ⟨0, _⟩ => some 0 | ⟨1, _⟩ => none | ⟨2, _⟩ => some 1,
        by rintro (_ | ⟨_ | _ | i, hi⟩) <;> [rfl; rfl; rfl; omega],
        by rintro ⟨_ | _ | _ | k, hk⟩ <;> [rfl; rfl; rfl; omega]⟩,
        by rintro (_ | ⟨_ | _ | i, hi⟩) (_ | ⟨_ | _ | j, hj⟩) <;>
          first | omega | simp [pathGraph_adj]⟩⟩⟩
    · exfalso; let x (j : Fin 3) := e.symm (some ⟨j.val, by omega⟩)
      have hc : ∀ j : Fin 3, G.Adj (e.symm none).1 (x j).1 := fun j ↦
        (e.symm.map_adj_iff (v := none) (w := some ⟨j.val, by omega⟩)).mpr
          (optionStarGraph_adj_none_some _ _)
      have hne : ∀ {a b : Fin 3}, a ≠ b → (x a).1 ≠ (x b).1 := fun hab h ↦ hab (Fin.ext
        (congrArg (Fin.val (n := k + 3)) (Option.some.inj (e.symm.injective (Subtype.ext h)))))
      rcases hcf _ _ _ _ (hc 0) (hc 1) (hc 2)
          (hne (by decide)) (hne (by decide)) (hne (by decide)) with h | h | h <;>
        exact absurd (e.symm.map_adj_iff.mp h) (not_optionStarGraph_adj_some_some _ _ _)
  · exact hpath

private lemma isInducedPathSet_subset_of_adj_common {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hS : IsInducedPathSet G S) {v₁ v₂ : V} (hv₁ : v₁ ∈ S) (hv₂ : v₂ ∈ S) (hne : v₁ ≠ v₂)
    {c : Option V} (hc : c.elim (G.Adj v₁ v₂) (fun u ↦ u ∈ S ∧ G.Adj v₁ u ∧ G.Adj v₂ u))
    (hnbr : ∀ z ∈ S, z ≠ v₁ → z ≠ v₂ → (∀ u, c = some u → z ≠ u) → ¬ (G.Adj v₁ z ∨ G.Adj v₂ z)) :
    ∀ z ∈ S, z = v₁ ∨ z = v₂ ∨ (∃ u, c = some u ∧ z = u) := by
  intro z hz; by_contra hnot; obtain ⟨k, _, ⟨e⟩⟩ := hS
  let p₁ := e ⟨v₁, hv₁⟩; let p₂ := e ⟨v₂, hv₂⟩; let pz := e ⟨z, hz⟩
  have hze : ∀ {w} (hw : w ∈ S), z ≠ w → pz.val ≠ (e ⟨w, hw⟩).val :=
    fun hw hzw h ↦ hzw (congrArg Subtype.val (e.injective (Fin.ext h)))
  have hz1 := hze hv₁ fun h ↦ hnot (Or.inl h)
  have hz2 := hze hv₂ fun h ↦ hnot (Or.inr (Or.inl h))
  have hp12 : p₁.val ≠ p₂.val := Fin.val_ne_of_ne fun h ↦ hne (congrArg Subtype.val (e.injective h))
  let lo := if p₁.val ≤ p₂.val then p₁ else p₂; let hi := if p₁.val ≤ p₂.val then p₂ else p₁
  have hlo_hi : lo.val ≤ hi.val := by dsimp [lo, hi]; split_ifs <;> omega
  have hinterval : (pz.val < lo.val ∨ hi.val < pz.val) ∧
      (∀ q : Fin k, q.val < lo.val ∨ hi.val < q.val → ∀ u, c = some u → (e.symm q).1 ≠ u) := by
    rcases c with _ | u
    · have h01 := pathGraph_adj.mp ((e.map_adj_iff (v := ⟨v₁, hv₁⟩) (w := ⟨v₂, hv₂⟩)).mpr hc)
      exact ⟨by dsimp [lo, hi]; split_ifs <;> omega, fun _ _ _ h ↦ by cases h⟩
    · rcases hc with ⟨huS, h1u, h2u⟩; let pu := e ⟨u, huS⟩
      have h1u' := pathGraph_adj.mp ((e.map_adj_iff (v := ⟨v₁, hv₁⟩) (w := ⟨u, huS⟩)).mpr h1u)
      have h2u' := pathGraph_adj.mp ((e.map_adj_iff (v := ⟨v₂, hv₂⟩) (w := ⟨u, huS⟩)).mpr h2u)
      have hzu := hze huS fun h ↦ hnot (Or.inr (Or.inr ⟨u, rfl, h⟩))
      refine ⟨by dsimp [lo, hi]; split_ifs <;> omega, fun q hq u' hu' hqu ↦ ?_⟩
      cases hu'
      have := congrArg Fin.val (e.symm_apply_eq.mp (Subtype.ext hqu : e.symm q = ⟨u, huS⟩))
      dsimp [lo, hi, pu] at hq this; split_ifs at hq <;> omega
  obtain ⟨q, hqout, hq12⟩ : ∃ q : Fin k, (q.val < lo.val ∨ hi.val < q.val) ∧
      ((pathGraph k).Adj p₁ q ∨ (pathGraph k).Adj p₂ q) := by
    rcases hinterval.1 with hlt | hgt
    · refine ⟨⟨lo.val - 1, by omega⟩, Or.inl (by dsimp; omega), ?_⟩
      have hadj : (pathGraph k).Adj ⟨lo.val - 1, by omega⟩ lo :=
        pathGraph_adj.mpr (Or.inl (by dsimp; omega))
      dsimp [lo] at hadj ⊢; split_ifs at hadj ⊢ <;> [exact Or.inl hadj.symm; exact Or.inr hadj.symm]
    · refine ⟨⟨hi.val + 1, by omega⟩, Or.inr (by dsimp; omega), ?_⟩
      have hadj : (pathGraph k).Adj ⟨hi.val + 1, by omega⟩ hi := pathGraph_adj.mpr (Or.inr rfl)
      dsimp [hi] at hadj ⊢; split_ifs at hadj ⊢ <;> [exact Or.inr hadj.symm; exact Or.inl hadj.symm]
  have hne_end : ∀ {v : V} {hv : v ∈ S}, (e ⟨v, hv⟩).val = lo.val ∨ (e ⟨v, hv⟩).val = hi.val →
      (e.symm q).1 ≠ v := fun {v} {hv} _ h ↦ by
    have := congrArg Fin.val (e.symm_apply_eq.mp (Subtype.ext h : e.symm q = ⟨v, hv⟩)); omega
  have hadj_q : ∀ {v : V} {hv : v ∈ S}, (pathGraph k).Adj (e ⟨v, hv⟩) q → G.Adj v (e.symm q).1 :=
    fun h ↦ (e.map_adj_iff (v := ⟨_, _⟩) (w := e.symm q)).mp (by rw [e.apply_symm_apply]; exact h)
  exact hnbr (e.symm q).1 (e.symm q).2
    (hne_end (v := v₁) (hv := hv₁) (by dsimp [lo, hi]; split_ifs <;> omega))
    (hne_end (v := v₂) (hv := hv₂) (by dsimp [lo, hi]; split_ifs <;> omega)) (hinterval.2 q hqout)
    (hq12.elim (fun h ↦ Or.inl (hadj_q h)) (fun h ↦ Or.inr (hadj_q h)))

private lemma not_both_adj_two_of_isInducedPathSet {V : Type*} {G : SimpleGraph V}
    {S : Set V} (hS : IsInducedPathSet G S) {a b x y : V}
    (ha : a ∈ S) (hb : b ∈ S) (hx : x ∈ S) (hy : y ∈ S) (hab : a ≠ b) (hxy : x ≠ y)
    (hax : G.Adj a x) (hay : G.Adj a y) (hbx : G.Adj b x) (hby : G.Adj b y) : False := by
  obtain ⟨k, _, ⟨e⟩⟩ := hS
  have he : ∀ {u v : V} (hu : u ∈ S) (hv : v ∈ S), G.Adj u v →
      (e ⟨u, hu⟩).val + 1 = (e ⟨v, hv⟩).val ∨ (e ⟨v, hv⟩).val + 1 = (e ⟨u, hu⟩).val :=
    fun hu hv huv ↦ pathGraph_adj.mp ((e.map_adj_iff (v := ⟨_, hu⟩) (w := ⟨_, hv⟩)).mpr huv)
  have hne : ∀ {u v : V} (hu : u ∈ S) (hv : v ∈ S), u ≠ v → (e ⟨u, hu⟩).val ≠ (e ⟨v, hv⟩).val :=
    fun hu hv h h' ↦ h (congrArg Subtype.val (e.injective (Fin.ext h')))
  have := he ha hx hax; have := he ha hy hay; have := he hb hx hbx; have := he hb hy hby
  have := hne ha hb hab; have := hne hx hy hxy; omega

private lemma not_bipartite_of_triangle {V : Type*} {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) : ¬ G.IsBipartite := by
  rintro ⟨col⟩; have h1 := col.valid hab; have h2 := col.valid hbc; have h3 := col.valid hac; omega

private lemma nat_mul_add_div_eq {i k n : ℕ} (hk : k < n + 1) :
    (i * (n + 1) + k) / (n + 1) = i := by
  rw [Nat.mul_comm i (n + 1), Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt hk, add_zero]

private lemma nat_mul_add_mod_eq {i k n : ℕ} (hk : k < n + 1) :
    (i * (n + 1) + k) % (n + 1) = k := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]

private lemma nat_le_of_mul_add_lt {a b k n : ℕ} (hk : k < n + 1)
    (h : a * (n + 1) ≤ b * (n + 1) + k) : a ≤ b := by
  by_contra! hlt; have := Nat.mul_le_mul_right (n + 1) (show b + 1 ≤ a from hlt); nlinarith

private def chainCoord {m n : ℕ} {C : Type*} (blk : C → Fin (m - 1)) : (Fin m × Fin n) ⊕ C → ℕ
  | .inl (i, k) => i.val * (n + 1) + k.val
  | .inr c => (blk c).val * (n + 1) + n

private lemma chainCoord_le_top {m n : ℕ} {C : Type*} (blk : C → Fin (m - 1))
    (hm : 2 ≤ m) (hn : 1 ≤ n) (v : (Fin m × Fin n) ⊕ C) :
    chainCoord blk v ≤ (m - 1) * (n + 1) + (n - 1) := by
  rcases v with ⟨i, k⟩ | c <;> dsimp [chainCoord]
  · have := Nat.mul_le_mul_right (n + 1) (show i.val ≤ m - 1 by have := i.isLt; omega)
    have := k.isLt; omega
  · have := Nat.mul_le_mul_right (n + 1) (blk c).isLt; rw [Nat.succ_mul] at this; omega

private lemma chainCoord_step_one {m n : ℕ} {C : Type*} {G : SimpleGraph ((Fin m × Fin n) ⊕ C)}
    (blk : C → Fin (m - 1))
    (hll : ∀ p q, G.Adj (.inl p) (.inl q) →
      p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val))
    (hlr : ∀ p c, G.Adj (.inl p) (.inr c) →
      (p.1.val = (blk c).val ∧ p.2.val + 1 = n) ∨ (p.1.val = (blk c).val + 1 ∧ p.2.val = 0))
    (hrr : ∀ c₁ c₂, G.Adj (.inr c₁) (.inr c₂) → blk c₁ = blk c₂) : ∀ u v, G.Adj u v →
      chainCoord blk u ≤ chainCoord blk v + 1 ∧ chainCoord blk v ≤ chainCoord blk u + 1 := by
  rintro (⟨_, _⟩ | c₁) (⟨_, _⟩ | c₂) huv
  · obtain ⟨hii, _⟩ := hll _ _ huv; dsimp at *; simp only [chainCoord]; rw [hii]; omega
  · rcases hlr _ c₂ huv with ⟨hi, _⟩ | ⟨hi, _⟩ <;>
      simp only [chainCoord] <;> rw [hi] <;> constructor <;> nlinarith
  · rcases hlr _ c₁ huv.symm with ⟨hi, _⟩ | ⟨hi, _⟩ <;>
      simp only [chainCoord] <;> rw [hi] <;> constructor <;> nlinarith
  · have h := hrr c₁ c₂ huv; simp only [chainCoord, h]; omega

private lemma eq_inl_of_chainCoord_eq {m n : ℕ} {C : Type*} {blk : C → Fin (m - 1)}
    {z : (Fin m × Fin n) ⊕ C} {i k : ℕ} (hk : k < n)
    (hz : chainCoord blk z = i * (n + 1) + k) : ∃ hi : i < m, z = .inl (⟨i, hi⟩, ⟨k, hk⟩) := by
  have hdiv := nat_mul_add_div_eq (i := i) (Nat.lt_succ_of_lt hk)
  have hmod := nat_mul_add_mod_eq (i := i) (Nat.lt_succ_of_lt hk)
  rcases z with ⟨iz, kz⟩ | c <;> simp only [chainCoord] at hz
  · have hiz : iz.val = i := by
      rw [← nat_mul_add_div_eq (i := iz.val) (Nat.lt_succ_of_lt kz.isLt), hz, hdiv]
    refine ⟨hiz ▸ iz.isLt, congrArg Sum.inl (Prod.ext (Fin.ext hiz) (Fin.ext ?_))⟩
    rw [hiz] at hz; exact Nat.add_left_cancel hz
  · have hmod' := nat_mul_add_mod_eq (i := (blk c).val) (Nat.lt_succ_self n)
    rw [← hz, hmod'] at hmod; omega

private lemma eq_inr_of_chainCoord_eq {m n : ℕ} {C : Type*} {blk : C → Fin (m - 1)}
    {z : (Fin m × Fin n) ⊕ C} {i : ℕ} (hz : chainCoord blk z = i * (n + 1) + n) :
    ∃ c : C, z = .inr c ∧ (blk c).val = i := by
  have hdiv := nat_mul_add_div_eq (i := i) (Nat.lt_succ_self n)
  have hmod := nat_mul_add_mod_eq (i := i) (Nat.lt_succ_self n)
  rcases z with ⟨iz, kz⟩ | c <;> simp only [chainCoord] at hz
  · have := nat_mul_add_mod_eq (i := iz.val) (Nat.lt_succ_of_lt kz.isLt)
    rw [← hz, this] at hmod; have := kz.isLt; omega
  · exact ⟨c, rfl, by rw [← nat_mul_add_div_eq (i := (blk c).val) (Nat.lt_succ_self n), hz, hdiv]⟩

private lemma abs_diff_le_of_walk {V : Type*} {G : SimpleGraph V} (coord : V → ℕ)
    (hstep : ∀ u v, G.Adj u v → coord u ≤ coord v + 1 ∧ coord v ≤ coord u + 1)
    {x y : V} (p : G.Walk x y) : coord y ≤ coord x + p.length ∧ coord x ≤ coord y + p.length := by
  induction p with
  | nil => simp
  | @cons u v _ huv _ ih => have := hstep u v huv; simp only [Walk.length_cons]; omega

private lemma exists_mem_support_chainCoord_eq {V : Type*} {G : SimpleGraph V}
    (coord : V → ℕ) (n : ℕ)
    (hstep : ∀ u v, G.Adj u v → coord u ≤ coord v + 2 ∧ coord v ≤ coord u + 2 ∧
      (coord u + 2 = coord v → (coord u + 1) % (n + 1) = n) ∧
      (coord v + 2 = coord u → (coord v + 1) % (n + 1) = n))
    {x y : V} (p : G.Walk x y) {q : ℕ} (hx : coord x ≤ q) (hy : q ≤ coord y)
    (hq : q % (n + 1) < n) : ∃ z ∈ p.support, coord z = q := by
  induction p with
  | nil => exact ⟨_, Walk.start_mem_support _, by omega⟩
  | @cons u v _ huv _ ih =>
    have h1 := hstep u v huv
    by_cases hv : coord v ≤ q
    · obtain ⟨z, hz, hzq⟩ := ih hv hy; exact ⟨z, List.mem_cons_of_mem u hz, hzq⟩
    · by_cases huq : coord u = q
      · exact ⟨u, Walk.start_mem_support _, huq⟩
      · have hmod := h1.2.2.1 (by omega); rw [← show q = coord u + 1 by omega] at hmod; omega

private lemma exists_mem_support_coord_eq_of_stepOne {V : Type*} {G : SimpleGraph V}
    (coord : V → ℕ) (hstep : ∀ u v, G.Adj u v → coord u ≤ coord v + 1 ∧ coord v ≤ coord u + 1)
    {x y : V} (p : G.Walk x y) {q : ℕ} (hx : coord x ≤ q) (hy : q ≤ coord y) :
    ∃ z ∈ p.support, coord z = q :=
  exists_mem_support_chainCoord_eq coord (q + 1) (fun u v huv ↦
    let ⟨_, _⟩ := hstep u v huv; ⟨by omega, by omega, fun _ ↦ by omega, fun _ ↦ by omega⟩)
    p hx hy (by rw [Nat.mod_eq_of_lt (by omega)]; omega)

private def chainZone {m n : ℕ} {C : Type*} (blk : C → Fin (m - 1)) (a : Fin (m - 1)) :
    Set ((Fin m × Fin n) ⊕ C) :=
  {v | a.val * (n + 1) ≤ chainCoord blk v ∧ chainCoord blk v ≤ (a.val + 1) * (n + 1) + (n - 1)}

private lemma row_eq_of_mem_chainZone_inl {m n : ℕ} {C : Type*} {blk : C → Fin (m - 1)}
    {a : Fin (m - 1)} {i : Fin m} {k : Fin n}
    (hmem : (.inl (i, k) : (Fin m × Fin n) ⊕ C) ∈ chainZone blk a) :
    i.val = a.val ∨ i.val = a.val + 1 := by
  simp only [chainZone, Set.mem_ofPred_eq, chainCoord] at hmem
  have := nat_le_of_mul_add_lt (Nat.lt_succ_of_lt k.isLt) hmem.1
  have := nat_le_of_mul_add_lt (show n - 1 < n + 1 by omega)
    (Nat.le_trans (Nat.le_add_right _ _) hmem.2); omega

private lemma blk_eq_of_mem_chainZone_inr {m n : ℕ} {C : Type*} {blk : C → Fin (m - 1)}
    {a : Fin (m - 1)} (hn : 1 ≤ n) {c : C}
    (hmem : (.inr c : (Fin m × Fin n) ⊕ C) ∈ chainZone blk a) : blk c = a := by
  simp only [chainZone, Set.mem_ofPred_eq, chainCoord] at hmem
  have := nat_le_of_mul_add_lt (Nat.lt_succ_self n) hmem.1
  have : (blk c).val ≤ a.val := by
    by_contra! h; have := Nat.mul_le_mul_right (n + 1) (show a.val + 1 ≤ (blk c).val from h); omega
  exact Fin.ext (by omega)

private lemma exists_zone_embedding {m n : ℕ} {C : Type*} (blk : C → Fin (m - 1))
    {G : SimpleGraph ((Fin m × Fin n) ⊕ C)} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hstep : ∀ u v, G.Adj u v →
      chainCoord blk u ≤ chainCoord blk v + 2 ∧ chainCoord blk v ≤ chainCoord blk u + 2 ∧
      (chainCoord blk u + 2 = chainCoord blk v → (chainCoord blk u + 1) % (n + 1) = n) ∧
      (chainCoord blk v + 2 = chainCoord blk u → (chainCoord blk v + 1) % (n + 1) = n))
    {W : Type*} [Finite W] {A : SimpleGraph W} (hconn : A.Connected)
    (hcard : Nat.card W ≤ n) (f : A ↪g G) :
    ∃ a : Fin (m - 1), Nonempty (A ↪g G.induce (chainZone blk a)) := by
  classical
  have : Fintype W := Fintype.ofFinite W
  have hne : (Finset.univ : Finset W).Nonempty := Finset.univ_nonempty_iff.mpr hconn.nonempty
  obtain ⟨xmin, -, hxmin⟩ := Finset.exists_min_image Finset.univ (fun w ↦ chainCoord blk (f w)) hne
  obtain ⟨xmax, -, hxmax⟩ := Finset.exists_max_image Finset.univ (fun w ↦ chainCoord blk (f w)) hne
  let pmin := chainCoord blk (f xmin); let pmax := chainCoord blk (f xmax)
  let a : Fin (m - 1) := ⟨min (pmin / (n + 1)) (m - 2), by omega⟩
  have ha_lo : ∀ w : W, a.val * (n + 1) ≤ chainCoord blk (f w) := fun w ↦
    (Nat.mul_le_mul_right _ (min_le_left _ _)).trans
      ((Nat.div_mul_le_self pmin (n + 1)).trans (hxmin w (Finset.mem_univ w)))
  have ha_hi : ∀ w : W, chainCoord blk (f w) ≤ (a.val + 1) * (n + 1) + (n - 1) := by
    by_contra! hgt; obtain ⟨w₀, hw₀⟩ := hgt
    have hpmax_ge : (a.val + 1) * (n + 1) + n ≤ pmax :=
      le_trans (by omega) (hxmax w₀ (Finset.mem_univ w₀))
    have htop := chainCoord_le_top blk hm hn (f xmax)
    have ha_eq : a.val = pmin / (n + 1) := by
      have : pmin / (n + 1) ≤ m - 2 := by
        by_contra! hm1; have : a.val = m - 2 := by dsimp [a]; omega
        rw [this, show m - 2 + 1 = m - 1 by omega] at hpmax_ge; change pmax ≤ _ at htop; omega
      dsimp [a]; omega
    have hpmin_lt : pmin < (a.val + 1) * (n + 1) := by
      rw [ha_eq]; have := Nat.lt_div_mul_add (a := pmin) (b := n + 1) (by omega); nlinarith
    obtain ⟨pA⟩ := hconn.preconnected xmin xmax
    have hW_slot : ∀ k : Fin n, ∃ w : W, chainCoord blk (f w) = (a.val + 1) * (n + 1) + k.val :=
      fun k ↦ by
        obtain ⟨z, hz, hzc⟩ := exists_mem_support_chainCoord_eq (chainCoord blk) n hstep
          (pA.map f.toHom) (q := (a.val + 1) * (n + 1) + k.val)
          (le_of_lt (lt_of_lt_of_le hpmin_lt (Nat.le_add_right _ _)))
          (le_trans (by have := k.isLt; omega) hpmax_ge)
          (by rw [nat_mul_add_mod_eq (Nat.lt_succ_of_lt k.isLt)]; exact k.isLt)
        rw [Walk.support_map, List.mem_map] at hz; obtain ⟨w, -, rfl⟩ := hz; exact ⟨w, hzc⟩
    choose wk hwk using hW_slot
    let φ : Option (Fin n) → W | none => xmin | some k => wk k
    have hφ_inj : Function.Injective φ := fun u v huv ↦ by
      have hc : chainCoord blk (f (φ u)) = chainCoord blk (f (φ v)) := by rw [huv]
      rcases u with _ | k₁ <;> rcases v with _ | k₂ <;> dsimp [φ] at hc <;>
        simp only [hwk] at hc <;> first
        | rfl | (change pmin = _ at hc; omega)
        | (change _ = pmin at hc; omega) | exact congrArg some (Fin.ext (by omega))
    have hle := (Nat.card_le_card_of_injective φ hφ_inj).trans hcard
    simp only [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin] at hle; omega
  exact ⟨a, ⟨⟨⟨fun w ↦ ⟨f w, ha_lo w, ha_hi w⟩, fun _ _ h ↦ f.injective (congrArg Subtype.val h)⟩,
    fun {_ _} ↦ f.map_adj_iff⟩⟩⟩

end Helpers

/-! ### 3. Path-Type Lower Bounds (`\label{lem-nec-pathtype}`) -/

section Lemma42

/-- Lemma 4.2(1): For `2 ≤ m` and `3 ≤ n`, `⌈(m + 1) / 2⌉ = (m + 2) / 2 ≤ inspc (graphH1 m n)`. -/
theorem inspc_graphH1_ge_ceil {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n) :
    (m + 2) / 2 ≤ inspc (graphH1 m n) := by
  classical
  let α := Fin 2 ⊕ Fin (m - 1)
  let pt : Bool → α → (Fin m × Fin n) ⊕ (Fin (m - 1) × Bool)
    | false, .inl 0 => .inl (⟨0, by omega⟩, ⟨0, by omega⟩)
    | false, .inl 1 => .inl (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩)
    | false, .inr i => .inr (i, true)
    | true, .inl 0 => .inl (⟨0, by omega⟩, ⟨1, by omega⟩)
    | true, .inl 1 => .inl (⟨m - 1, by omega⟩, ⟨n - 2, by omega⟩)
    | true, .inr i => .inr (i, false)
  have hpt_inj : Function.Injective (Function.uncurry pt) := by
    rintro ⟨b₁, a₁ | i₁⟩ ⟨b₂, a₂ | i₂⟩ h
    · cases b₁ <;> cases b₂ <;> fin_cases a₁ <;> fin_cases a₂ <;> first | rfl |
        (simp only [Function.uncurry, pt, Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff] at h; omega)
    · cases b₁ <;> cases b₂ <;> fin_cases a₁ <;> simp [pt] at h
    · cases b₁ <;> cases b₂ <;> fin_cases a₂ <;> simp [pt] at h
    · cases b₁ <;> cases b₂ <;> dsimp only [Function.uncurry, pt] at h <;> cases h <;> rfl
  have hleaf_inj : Function.Injective (pt false) :=
    fun _ _ h ↦ (Prod.ext_iff.mp (@hpt_inj (false, _) (false, _) h)).2
  have hnbr_inj : Function.Injective (pt true) :=
    fun _ _ h ↦ (Prod.ext_iff.mp (@hpt_inj (true, _) (true, _) h)).2
  have hln : ∀ a b : α, pt false a ≠ pt true b :=
    fun a b h ↦ Bool.false_ne_true (congrArg Prod.fst (@hpt_inj (false, a) (true, b) h))
  have hnbr_adj : ∀ a v, (graphH1 m n).Adj (pt false a) v ↔ v = pt true a := fun a v ↦ by
    rcases a with a | i
    · fin_cases a <;> rcases v with ⟨_, _⟩ | ⟨_, _ | _⟩ <;> simp [pt, Fin.ext_iff] <;> omega
    · rcases v with ⟨_, _⟩ | ⟨_, _ | _⟩ <;> simp [pt, Fin.ext_iff, eq_comm]
  have hno_walk : ∀ {a b : α}, a ≠ b →
      ∀ {x y : (Fin m × Fin n) ⊕ (Fin (m - 1) × Bool)} (p : (graphH1 m n).Walk x y),
      x = pt false a → y = pt false b → 3 ≤ p.length := by
    intro a b hab x y p hx hy; by_contra! hlt
    cases p with
    | nil => exact hab (hleaf_inj (hx.symm.trans hy))
    | @cons _ u₁ _ h0 p₁ => cases p₁ with
      | nil => exact absurd ((hnbr_adj a _).mp (hx ▸ hy ▸ h0)) (hln b a)
      | @cons _ _ _ h1 p₂ => cases p₂ with
        | nil => exact hab (hnbr_inj (((hnbr_adj a u₁).mp (hx ▸ h0)).symm.trans
            ((hnbr_adj b u₁).mp (hy ▸ h1.symm))))
        | cons _ _ => simp only [Walk.length_cons] at hlt; omega
  obtain ⟨fam, hcard, hcov⟩ := exists_isInducedSPCover_card_eq_inspc (graphH1 m n)
  rw [isInducedCover_familySP_iff] at hcov
  have hbd : ∀ S ∈ fam, ({a : α | pt false a ∈ S}).ncard ≤ 2 := fun S hS ↦ by
    rcases hcov.1 S hS with hstar | hpath
    · refine (ncard_le_one_of_subsingleton fun a ha b hb ↦ ?_).trans (by omega)
      by_contra hne; obtain ⟨p, _⟩ := walk_length_le_two_of_isInducedStarSet hstar ha hb
      have := hno_walk hne p rfl rfl; omega
    · refine ncard_le_two_of_isInducedPathSet_of_clique_nbrs hpath (pt false) hleaf_inj
        fun a x y hax hay hxy ↦ by rw [hnbr_adj] at hax hay; exact absurd (hax.trans hay.symm) hxy
  have hcnt := card_le_mul_card_of_cover fam (pt false) 2 (fun a ↦ hcov.2 (pt false a)) hbd
  simp only [α, Fintype.card_sum, Fintype.card_fin] at hcnt; rw [hcard] at hcnt; omega

/-- Lemma 4.2(1): For `2 ≤ m` and `3 ≤ n`, `(m + 1) / 2 ≤ inspc (graphH1 m n)`. -/
theorem inspc_graphH1_ge {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n) :
    (m + 1) / 2 ≤ inspc (graphH1 m n) :=
  (Nat.div_le_div_right (by omega)).trans (inspc_graphH1_ge_ceil hm hn)

/-- Lemma 4.2(2): For `2 ≤ m` and `3 ≤ n`, `⌈(m + 1) / 2⌉ = (m + 2) / 2 ≤ inspc (graphH2 m n)`. -/
theorem inspc_graphH2_ge_ceil {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n) :
    (m + 2) / 2 ≤ inspc (graphH2 m n) := by
  classical
  have hnbr_inr : ∀ (i : Fin (m - 1)) (z : (Fin m × Fin n) ⊕ Fin (m - 1)),
      (graphH2 m n).Adj (.inr i) z → z = .inl (⟨i.val, by omega⟩, ⟨n - 1, by omega⟩) ∨
        z = .inl (⟨i.val + 1, by omega⟩, ⟨0, by omega⟩) := fun i z hz ↦ by
    rcases z with ⟨i', k'⟩ | j <;> simp [Fin.ext_iff] at hz ⊢; omega
  have hcf := clawFree_of_nbrs (G := graphH2 m n) fun c ↦ by
    rcases c with ⟨i, k⟩ | i
    · by_cases hk0 : k.val = 0
      · by_cases hi0 : i.val = 0
        · refine Or.inl ⟨.inl (i, ⟨1, by omega⟩), .inl (i, ⟨1, by omega⟩), fun x hx ↦ ?_⟩
          rcases x with ⟨_, _⟩ | _ <;> simp [Fin.ext_iff] at hx ⊢ <;> omega
        · refine Or.inr ⟨.inl (i, ⟨1, by omega⟩),
            .inl (⟨i.val - 1, by omega⟩, ⟨n - 1, by omega⟩), .inr ⟨i.val - 1, by omega⟩,
            by simp; omega, fun x hx ↦ ?_⟩
          rcases x with ⟨_, _⟩ | _ <;> simp [hk0, Fin.ext_iff] at hx ⊢ <;> omega
      · by_cases hkn : k.val + 1 = n
        · by_cases him : i.val + 1 = m
          · refine Or.inl ⟨.inl (i, ⟨n - 2, by omega⟩), .inl (i, ⟨n - 2, by omega⟩), fun x hx ↦ ?_⟩
            rcases x with ⟨_, _⟩ | _ <;> simp [Fin.ext_iff] at hx ⊢ <;> omega
          · refine Or.inr ⟨.inl (i, ⟨n - 2, by omega⟩), .inl (⟨i.val + 1, by omega⟩, ⟨0, by omega⟩),
              .inr ⟨i.val, by omega⟩, by simp, fun x hx ↦ ?_⟩
            rcases x with ⟨_, _⟩ | _ <;> simp [hkn, Fin.ext_iff] at hx ⊢ <;> omega
        · refine Or.inl ⟨.inl (i, ⟨k.val - 1, by omega⟩), .inl (i, ⟨k.val + 1, by omega⟩),
            fun x hx ↦ ?_⟩
          rcases x with ⟨_, _⟩ | _ <;> simp [Fin.ext_iff] at hx ⊢ <;> omega
    · exact Or.inl ⟨_, _, hnbr_inr i⟩
  let α := Fin 2 ⊕ Fin (m - 1)
  let f : α → (Fin m × Fin n) ⊕ Fin (m - 1)
    | .inl 0 => .inl (⟨0, by omega⟩, ⟨0, by omega⟩)
    | .inl 1 => .inl (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) | .inr i => .inr i
  have hf_inj : Function.Injective f := by rintro (a | i) (b | j) h <;> first
    | (fin_cases a <;> fin_cases b <;> first | rfl | (simp [f, Fin.ext_iff] at h; omega))
    | exact congrArg Sum.inr (Sum.inr.inj h)
    | ((try fin_cases a) <;> (try fin_cases b) <;> simp [f] at h)
  have hcl : ∀ a : α, ∀ x y, (graphH2 m n).Adj (f a) x → (graphH2 m n).Adj (f a) y →
      x ≠ y → (graphH2 m n).Adj x y := fun a x y hax hay hxy ↦ by
    rcases a with a | i
    · fin_cases a <;> rcases x with ⟨_, _⟩ | _ <;> rcases y with ⟨_, _⟩ | _ <;>
        simp [f, Fin.ext_iff] at hax hay hxy ⊢ <;> omega
    · rcases hnbr_inr i x hax with rfl | rfl <;> rcases hnbr_inr i y hay with rfl | rfl <;>
        first | exact absurd rfl hxy | (simp; omega)
  obtain ⟨fam, hcard, hcov⟩ := exists_isInducedSPCover_card_eq_inspc (graphH2 m n)
  rw [isInducedCover_familySP_iff] at hcov
  have hcnt := card_le_mul_card_of_cover fam f 2 (fun a ↦ hcov.2 (f a)) fun S hS ↦
    ncard_le_two_of_isInducedPathSet_of_clique_nbrs
      (isInducedPathSet_of_isInducedSPSet_of_clawFree hcf (hcov.1 S hS)) f hf_inj hcl
  simp only [α, Fintype.card_sum, Fintype.card_fin] at hcnt; rw [hcard] at hcnt; omega

/-- Lemma 4.2(2): For `2 ≤ m` and `3 ≤ n`, `(m + 1) / 2 ≤ inspc (graphH2 m n)`. -/
theorem inspc_graphH2_ge {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n) :
    (m + 1) / 2 ≤ inspc (graphH2 m n) :=
  (Nat.div_le_div_right (by omega)).trans (inspc_graphH2_ge_ceil hm hn)

/-- Lemma 4.2(3): For `2 ≤ m` and `3 ≤ n`, $\mathrm{inspc}(H^{(3)}_{m,n}) \ge m$. -/
theorem inspc_graphH3_ge {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n) :
    m ≤ inspc (graphH3 m n) := by
  classical
  let α := Option (Fin (m - 1) × Fin m)
  let f : α → (Fin m × Fin n) ⊕ (Fin (m - 1) × Fin m)
    | none => .inl (⟨0, by omega⟩, ⟨0, by omega⟩) | some q => .inr q
  have hf_inj : Function.Injective f := by rintro (_ | p) (_ | q) h <;> simp_all [f]
  let blk : Fin (m - 1) × Fin m → Fin (m - 1) := Prod.fst
  let coord : (Fin m × Fin n) ⊕ (Fin (m - 1) × Fin m) → ℕ := chainCoord blk
  have hstep : ∀ u v, (graphH3 m n).Adj u v → coord u ≤ coord v + 1 ∧ coord v ≤ coord u + 1 :=
    chainCoord_step_one blk (fun _ _ ↦ (graphH3_adj_inl_inl _ _ _ _).mp)
      (fun _ _ ↦ (graphH3_adj_inl_inr _ _ _ _).mp) (fun _ _ h ↦ False.elim (by simp at h))
  obtain ⟨fam, hcard, hcov⟩ := exists_isInducedSPCover_card_eq_inspc (graphH3 m n)
  rw [isInducedCover_familySP_iff] at hcov
  have hbd : ∀ S ∈ fam, ({a : α | f a ∈ S}).ncard ≤ m := fun S hS ↦ by
    rcases hcov.1 S hS with hstar | hpath
    · by_cases hnone : f none ∈ S
      · refine (ncard_le_one_of_subsingleton fun a ha b hb ↦ ?_).trans (by omega)
        have hdist : ∀ c : α, f c ∈ S → c = none := fun
          | none, _ => rfl
          | some _, hc => False.elim <| by
              obtain ⟨p, _⟩ := walk_length_le_two_of_isInducedStarSet hstar hnone hc
              have := (abs_diff_le_of_walk coord hstep p).1
              simp only [f, coord, chainCoord] at this; nlinarith
        exact (hdist a ha).trans (hdist b hb).symm
      · by_cases hne : ∃ i₀ j₀, (.inr (i₀, j₀) : (Fin m × Fin n) ⊕ _) ∈ S
        · obtain ⟨i₀, j₀, hmem0⟩ := hne
          refine ncard_le_of_injective_fin (fun
            | ⟨none, hx⟩ => absurd hx hnone | ⟨some (_, j), _⟩ => j) ?_
          rintro ⟨_ | ⟨i₁, j₁⟩, hx⟩ ⟨_ | ⟨i₂, j₂⟩, hy⟩ hxy <;> first
            | exact absurd hx hnone | exact absurd hy hnone
            | (have hrow : ∀ {i j}, .inr (i, j) ∈ S → i = i₀ := fun {i j} hij ↦ by
                obtain ⟨p, _⟩ := walk_length_le_two_of_isInducedStarSet hstar hmem0 hij
                have d := abs_diff_le_of_walk coord hstep p; simp only [coord, chainCoord, blk] at d
                exact Fin.ext (by by_contra h'; cases lt_or_gt_of_ne h' <;> nlinarith)
               exact Subtype.ext (congrArg some (Prod.ext ((hrow hx).trans (hrow hy).symm) hxy)))
        · refine (ncard_le_one_of_subsingleton fun a ha _ _ ↦ ?_).trans (by omega)
          rcases a with _ | ⟨i, j⟩ <;> [exact absurd ha hnone; exact absurd ⟨i, j, ha⟩ hne]
    · by_cases hmulti : ∃ (i₀ : Fin (m - 1)) (j₁ j₂ : Fin m),
          j₁ ≠ j₂ ∧ .inr (i₀, j₁) ∈ S ∧ .inr (i₀, j₂) ∈ S
      · obtain ⟨i₀, j₁, j₂, hjne, hv1, hv2⟩ := hmulti
        let a₀ : (Fin m × Fin n) ⊕ (Fin (m - 1) × Fin m) :=
          .inl (⟨i₀.val, by omega⟩, ⟨n - 1, by omega⟩)
        let b₀ : (Fin m × Fin n) ⊕ (Fin (m - 1) × Fin m) :=
          .inl (⟨i₀.val + 1, by omega⟩, ⟨0, by omega⟩)
        have hadj_ab : ∀ j, (graphH3 m n).Adj (.inr (i₀, j)) a₀ ∧
            (graphH3 m n).Adj (.inr (i₀, j)) b₀ := fun _ ↦ ⟨by simp [a₀]; omega, by simp [b₀]⟩
        have hnbr_ab : ∀ (j : Fin m) z, (graphH3 m n).Adj (.inr (i₀, j)) z → z = a₀ ∨ z = b₀ := by
          rintro j (⟨_, _⟩ | ⟨_, _⟩) hz <;> simp [a₀, b₀, Fin.ext_iff] at hz ⊢; omega
        have hnot_both : ¬ (a₀ ∈ S ∧ b₀ ∈ S) := fun ⟨haS, hbS⟩ ↦
          not_both_adj_two_of_isInducedPathSet hpath haS hbS hv1 hv2
            (by simp [a₀, b₀, Fin.ext_iff]) (fun h ↦ hjne (Prod.mk.inj (Sum.inr.inj h)).2)
            (hadj_ab j₁).1.symm (hadj_ab j₂).1.symm (hadj_ab j₁).2.symm (hadj_ab j₂).2.symm
        obtain ⟨c, hc_mem, hcS⟩ : ∃ c ∈ ({a₀, b₀} : Set _), c ∈ S := by
          obtain ⟨p⟩ := hpath.connected.preconnected ⟨_, hv1⟩ ⟨_, hv2⟩
          cases p with
          | nil => exact absurd rfl hjne
          | @cons _ w _ hw _ => rcases hnbr_ab j₁ w.1 hw with h | h <;>
              [exact ⟨a₀, Or.inl rfl, h ▸ w.2⟩; exact ⟨b₀, Or.inr rfl, h ▸ w.2⟩]
        have hc_uniq : ∀ {j z}, z ∈ S → (graphH3 m n).Adj (.inr (i₀, j)) z → z = c :=
          fun {j z} hz hadj ↦ by
            rcases hnbr_ab j z hadj with rfl | rfl <;> rcases hc_mem with rfl | rfl <;>
              [rfl; exact absurd ⟨hz, hcS⟩ hnot_both; exact absurd ⟨hcS, hz⟩ hnot_both; rfl]
        have hsub3 := isInducedPathSet_subset_of_adj_common hpath hv1 hv2
          (fun h ↦ hjne (Prod.mk.inj (Sum.inr.inj h)).2) (c := some c)
          ⟨hcS, hc_mem.elim (fun h ↦ h ▸ (hadj_ab j₁).1) (fun h ↦ h ▸ (hadj_ab j₁).2),
            hc_mem.elim (fun h ↦ h ▸ (hadj_ab j₂).1) (fun h ↦ h ▸ (hadj_ab j₂).2)⟩
          fun z hz _ _ hzc hadj ↦ hzc c rfl (hadj.elim (hc_uniq hz) (hc_uniq hz))
        refine ((Set.ncard_le_ncard (t := ({some (i₀, j₁), some (i₀, j₂)} : Set α))
          (fun u hu ↦ ?_) (Set.toFinite _)).trans (Set.ncard_insert_le _ _)).trans (by simp; omega)
        rcases hsub3 (f u) hu with h1 | h2 | ⟨_, hcw, h3⟩
        · exact Or.inl (hf_inj h1)
        · exact Or.inr (hf_inj h2)
        · cases hcw; rcases u with _ | _ <;> rcases hc_mem with rfl | rfl <;>
            simp [a₀, b₀, f, Fin.ext_iff] at h3 ⊢; omega
      · push Not at hmulti
        refine ncard_le_of_injective_fin (fun
          | ⟨none, _⟩ => ⟨0, by omega⟩ | ⟨some (i, _), _⟩ => ⟨i.val + 1, by omega⟩) ?_
        rintro ⟨_ | ⟨i₁, j₁⟩, hx⟩ ⟨_ | ⟨i₂, j₂⟩, hy⟩ hxy <;> first
          | rfl | (exfalso; have := congrArg Fin.val hxy; dsimp at this; omega)
          | (have hi : i₁ = i₂ := Fin.ext (by have := congrArg Fin.val hxy; dsimp at this; omega)
             subst hi; exact Subtype.ext (congrArg some (Prod.ext rfl
               (by by_contra hjne; exact hmulti i₁ j₁ j₂ hjne hx hy))))
  have hcnt := card_le_mul_card_of_cover fam f m (fun a ↦ hcov.2 (f a)) hbd
  simp only [α, Fintype.card_option, Fintype.card_prod, Fintype.card_fin] at hcnt
  by_contra! hlt; have := Nat.mul_le_mul_right m (show fam.card ≤ m - 1 by omega); omega

/-- Lemma 4.2(4): For `2 ≤ m` and `3 ≤ n`, $\mathrm{inspp}(H^{(4)}_{m,n}) \ge m$. -/
theorem inspp_graphH4_ge {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n) :
    m ≤ inspp (graphH4 m n) := by
  classical
  obtain ⟨fam, hcard, hpart⟩ := exists_isInducedSPPartition_card_eq_inspp (graphH4 m n)
  rw [isInducedPartition_familySP_iff] at hpart
  let blk : Fin (m - 1) × Fin 2 → Fin (m - 1) := Prod.fst
  let coord : (Fin m × Fin n) ⊕ (Fin (m - 1) × Fin 2) → ℕ := chainCoord blk
  have hstep : ∀ u v, (graphH4 m n).Adj u v → coord u ≤ coord v + 1 ∧ coord v ≤ coord u + 1 :=
    chainCoord_step_one blk (fun _ _ ↦ (graphH4_adj_inl_inl _ _ _ _).mp)
      (fun _ _ ↦ (graphH4_adj_inl_inr _ _ _ _).mp) (fun _ _ h ↦ False.elim (by simp at h))
  let toM : Fin (m - 1) → Fin m := fun i ↦ ⟨i.val, by omega⟩
  let u2 (i : Fin m) : (Fin m × Fin n) ⊕ (Fin (m - 1) × Fin 2) := .inl (i, ⟨1, by omega⟩)
  let R (i : Fin m) := (hpart.1.2 (u2 i)).choose
  have hR_mem (i : Fin m) : R i ∈ fam := (hpart.1.2 (u2 i)).choose_spec.1
  have hu2_mem (i : Fin m) : u2 i ∈ R i := (hpart.1.2 (u2 i)).choose_spec.2
  let I : Finset (Fin (m - 1)) := Finset.univ.filter fun i ↦ R (toM i) ≠ R ⟨i.val + 1, by omega⟩
  let J : Finset (Fin m) := insert ⟨m - 1, by omega⟩ (I.image toM)
  have hJ_card : J.card = I.card + 1 := by
    rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_image, toM, Fin.ext_iff]; rintro ⟨_, -, h⟩; omega),
      Finset.card_image_of_injective I (f := toM)
        fun _ _ h ↦ Fin.ext (congrArg (Fin.val (n := m)) h)]
  have hR_inj : Set.InjOn R (J : Set (Fin m)) := by
    have hlt_eq : ∀ {a b : Fin m}, a ∈ J → a.val < b.val → R a ≠ R b := fun {a b} ha hlt heq ↦ by
      have := b.isLt
      obtain ⟨i, hiI, rfl⟩ := Finset.mem_image.mp
        ((Finset.mem_insert.mp ha).resolve_left (Fin.ne_of_val_ne (show a.val ≠ m - 1 by omega)))
      obtain ⟨p⟩ := (hpart.1.1 (R (toM i)) (hR_mem _)).connected.preconnected
        ⟨u2 (toM i), hu2_mem _⟩ ⟨u2 b, heq ▸ hu2_mem b⟩
      obtain ⟨z, hz, hzc⟩ := exists_mem_support_coord_eq_of_stepOne coord hstep
        (p.map (Embedding.induce (R (toM i))).toHom) (q := (i.val + 1) * (n + 1) + 1)
        (by simp [coord, chainCoord, u2, toM]) (by simp [coord, chainCoord, u2]; nlinarith)
      rw [Walk.support_map, List.mem_map] at hz; obtain ⟨⟨z', hz'⟩, -, rfl⟩ := hz
      obtain ⟨_, hzeq⟩ := eq_inl_of_chainCoord_eq (by omega) hzc; dsimp at hzeq
      exact Set.disjoint_left.mp (hpart.2 (hR_mem _) (hR_mem _) (Finset.mem_filter.mp hiI).2)
        ((show z' = u2 ⟨i.val + 1, by omega⟩ by rw [hzeq]) ▸ hz') (hu2_mem _)
    intro a ha b hb heq; by_contra hab
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt <;>
      [exact hlt_eq ha hlt heq; exact hlt_eq hb hgt heq.symm]
  let Ic := Finset.univ \ I
  have hIc_card : Ic.card = m - 1 - I.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hR'_ex : ∀ j ∈ Ic, ∃ c : Fin 2, ∃ R' ∈ fam, R' = ({.inr (j, c)} : Set _) := by
    intro j hj
    have hReq : R (toM j) = R ⟨j.val + 1, by omega⟩ := by_contra fun h ↦
      (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    let S := R (toM j)
    have hS_mem : S ∈ fam := hR_mem _; have hj0_mem : u2 (toM j) ∈ S := hu2_mem _
    have hj1_mem : u2 ⟨j.val + 1, by omega⟩ ∈ S := by dsimp [S]; rw [hReq]; exact hu2_mem _
    have hS_path : IsInducedPathSet (graphH4 m n) S := (hpart.1.1 S hS_mem).elim
      (fun hstar ↦ False.elim <| by
        obtain ⟨p, _⟩ := walk_length_le_two_of_isInducedStarSet hstar hj0_mem hj1_mem
        have := (abs_diff_le_of_walk coord hstep p).1
        simp only [coord, chainCoord, u2, toM] at this; nlinarith) id
    obtain ⟨p⟩ := hS_path.connected.preconnected ⟨_, hj0_mem⟩ ⟨_, hj1_mem⟩
    have hwalk_hit : ∀ q, j.val * (n + 1) + 1 ≤ q → q ≤ (j.val + 1) * (n + 1) + 1 →
        ∃ z ∈ S, coord z = q := fun q hq1 hq2 ↦ by
      obtain ⟨z, hz, hzc⟩ := exists_mem_support_coord_eq_of_stepOne coord hstep
        (p.map (Embedding.induce S).toHom) (q := q)
        (by simpa [coord, chainCoord, u2, toM] using hq1)
        (by simpa [coord, chainCoord, u2] using hq2)
      rw [Walk.support_map, List.mem_map] at hz
      obtain ⟨⟨z', hz'⟩, -, rfl⟩ := hz; exact ⟨z', hz', hzc⟩
    let ua : (Fin m × Fin n) ⊕ (Fin (m - 1) × Fin 2) := .inl (toM j, ⟨n - 1, by omega⟩)
    let ub : (Fin m × Fin n) ⊕ (Fin (m - 1) × Fin 2) := .inl (⟨j.val + 1, by omega⟩, ⟨0, by omega⟩)
    have hua : ua ∈ S := by
      obtain ⟨_, hzS, hzc⟩ := hwalk_hit (j.val * (n + 1) + (n - 1)) (by omega)
        (by have := Nat.sub_le n 1; nlinarith)
      obtain ⟨_, hzeq⟩ := eq_inl_of_chainCoord_eq (by omega) hzc; simpa [ua, toM, hzeq] using hzS
    have hub : ub ∈ S := by
      obtain ⟨_, hzS, hzc⟩ := hwalk_hit ((j.val + 1) * (n + 1) + 0) (by nlinarith) (by omega)
      obtain ⟨_, hzeq⟩ := eq_inl_of_chainCoord_eq (by omega) hzc; simpa [ub, hzeq] using hzS
    obtain ⟨c₀, hc₀⟩ : ∃ c₀ : Fin 2, .inr (j, c₀) ∈ S := by
      obtain ⟨_, hzS, hzc⟩ := hwalk_hit (j.val * (n + 1) + n) (by omega) (by nlinarith)
      obtain ⟨⟨ic, jc⟩, rfl, hic⟩ := eq_inr_of_chainCoord_eq hzc
      exact ⟨jc, (Fin.ext hic : ic = j) ▸ hzS⟩
    let c : Fin 2 := if c₀ = 0 then 1 else 0
    have hc_ne : c ≠ c₀ := by fin_cases c₀ <;> simp [c]
    have hc_nmem : .inr (j, c) ∉ S := fun hc ↦ by
      have hadj : ∀ x : Fin 2, (graphH4 m n).Adj ua (.inr (j, x)) ∧
          (graphH4 m n).Adj ub (.inr (j, x)) := fun _ ↦ ⟨by simp [ua, toM]; omega, by simp [ub]⟩
      exact not_both_adj_two_of_isInducedPathSet hS_path hua hub hc₀ hc
        (by simp [ua, ub, toM, Fin.ext_iff]) (fun h ↦ hc_ne (Prod.mk.inj (Sum.inr.inj h)).2.symm)
        (hadj c₀).1 (hadj c).1 (hadj c₀).2 (hadj c).2
    obtain ⟨R', hR'_mem, hcR'⟩ := hpart.1.2 (.inr (j, c))
    have hR'_ne_S : R' ≠ S := fun heq ↦ hc_nmem (heq ▸ hcR')
    refine ⟨c, R', hR'_mem, Set.ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ hz ▸ hcR'⟩⟩
    obtain ⟨q⟩ := (hpart.1.1 R' hR'_mem).connected.preconnected ⟨_, hcR'⟩ ⟨z, hz⟩
    cases q with
    | nil => exact rfl
    | @cons _ w _ hw _ =>
      exfalso; rcases w with ⟨⟨i', k'⟩ | ⟨_, _⟩, hwR'⟩
      · rcases (graphH4_adj_inr_inl m n (j, c) (i', k')).mp hw with
          ⟨hi', hk'⟩ | ⟨hi', hk'⟩ <;> dsimp at hi' hk'
        · have h : (.inl (i', k') : _) = ua :=
            congrArg Sum.inl (Prod.ext (Fin.ext hi') (Fin.ext (by dsimp [ua]; omega)))
          exact Set.disjoint_left.mp (hpart.2 hR'_mem hS_mem hR'_ne_S) (h ▸ hwR') hua
        · have h : (.inl (i', k') : _) = ub :=
            congrArg Sum.inl (Prod.ext (Fin.ext hi') (Fin.ext (by dsimp [ub]; omega)))
          exact Set.disjoint_left.mp (hpart.2 hR'_mem hS_mem hR'_ne_S) (h ▸ hwR') hub
      · rw [induce_adj] at hw; exact not_graphH4_adj_inr_inr _ _ _ _ hw
  let cFn (j : Fin (m - 1)) : Fin 2 := if hj : j ∈ Ic then (hR'_ex j hj).choose else 0
  let R'fn (j : Fin (m - 1)) : Set ((Fin m × Fin n) ⊕ (Fin (m - 1) × Fin 2)) := {.inr (j, cFn j)}
  let famJ := J.image R; let famIc := Ic.image R'fn
  have hfamJ_card : famJ.card = I.card + 1 := (Finset.card_image_of_injOn hR_inj).trans hJ_card
  have hfamIc_card : famIc.card = Ic.card := Finset.card_image_of_injective _ fun j₁ j₂ heq ↦
    (Prod.mk.inj (Sum.inr.inj (by rw [← heq]; rfl : (.inr (j₁, cFn j₁) : _) ∈ R'fn j₂))).1
  have hdisj_fam : Disjoint famJ famIc := Finset.disjoint_left.mpr fun S hSJ hSIc ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hSJ; obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hSIc
    have : u2 i ∈ R'fn j := heq ▸ hu2_mem i; simp [R'fn, u2] at this
  have hle : famJ.card + famIc.card ≤ fam.card := (Finset.card_union_of_disjoint hdisj_fam) ▸
    Finset.card_le_card (Finset.union_subset
      (fun _ hS ↦ let ⟨i, _, h⟩ := Finset.mem_image.mp hS; h ▸ hR_mem i)
      (fun S hS ↦ by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hS
        obtain ⟨R', hR', heq⟩ := (hR'_ex j hj).choose_spec
        exact (show R' = R'fn j by simpa [R'fn, cFn, hj] using heq) ▸ hR'))
  have hI_le : I.card ≤ m - 1 := (Finset.card_filter_le _ _).trans_eq (by simp)
  omega

private lemma graphH5_clawFree {m n : ℕ} (hn : 3 ≤ n) :
    ∀ c x₁ x₂ x₃ : (Fin m × Fin n) ⊕ (Fin (m - 1) × Fin 2),
      (graphH5 m n).Adj c x₁ → (graphH5 m n).Adj c x₂ → (graphH5 m n).Adj c x₃ →
      x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
      (graphH5 m n).Adj x₁ x₂ ∨ (graphH5 m n).Adj x₁ x₃ ∨ (graphH5 m n).Adj x₂ x₃ :=
  clawFree_of_nbrs fun c ↦ by
    have hll : ∀ {i k i' k'}, (graphH5 m n).Adj (.inl (i, k)) (.inl (i', k')) →
        i' = i ∧ (k'.val + 1 = k.val ∨ k.val + 1 = k'.val) := fun h ↦
      let h' := (graphH5_adj_inl_inl m n _ _).mp h; ⟨h'.1.symm, by simpa using h'.2.symm⟩
    have hlr : ∀ {i k i' j'}, (graphH5 m n).Adj (.inl (i, k)) (.inr (i', j')) →
        (i.val = i'.val ∧ k.val + 1 = n) ∨ (i.val = i'.val + 1 ∧ k.val = 0) :=
      fun h ↦ by simpa using (graphH5_adj_inl_inr m n _ _).mp h
    rcases c with ⟨i, k⟩ | ⟨i, j⟩
    · by_cases hk0 : k.val = 0
      · by_cases hi0 : i.val = 0
        · refine Or.inl ⟨.inl (i, ⟨1, by omega⟩), .inl (i, ⟨1, by omega⟩), fun x hx ↦ ?_⟩
          rcases x with ⟨_, _⟩ | ⟨_, _⟩ <;> simp [Fin.ext_iff] at hx ⊢ <;> omega
        · refine Or.inr ⟨.inl (i, ⟨1, by omega⟩), .inr (⟨i.val - 1, by omega⟩, 0),
            .inr (⟨i.val - 1, by omega⟩, 1), by simp, fun x hx ↦ ?_⟩
          rcases x with ⟨i', k'⟩ | ⟨i', j'⟩
          · obtain ⟨rfl, _⟩ := hll hx; simp [Fin.ext_iff]; omega
          · have := hlr hx; have := j'.isLt
            simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_zero, Fin.val_one]; omega
      · by_cases hkn : k.val + 1 = n
        · by_cases him : i.val + 1 = m
          · refine Or.inl ⟨.inl (i, ⟨n - 2, by omega⟩), .inl (i, ⟨n - 2, by omega⟩), fun x hx ↦ ?_⟩
            rcases x with ⟨_, _⟩ | ⟨_, _⟩ <;> simp [Fin.ext_iff] at hx ⊢ <;> omega
          · refine Or.inr ⟨.inl (i, ⟨n - 2, by omega⟩), .inr (⟨i.val, by omega⟩, 0),
              .inr (⟨i.val, by omega⟩, 1), by simp, fun x hx ↦ ?_⟩
            rcases x with ⟨i', k'⟩ | ⟨i', j'⟩
            · obtain ⟨rfl, _⟩ := hll hx; simp [Fin.ext_iff]; omega
            · have := hlr hx; have := j'.isLt
              simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_zero, Fin.val_one]
              omega
        · refine Or.inl ⟨.inl (i, ⟨k.val - 1, by omega⟩), .inl (i, ⟨k.val + 1, by omega⟩),
            fun x hx ↦ ?_⟩
          rcases x with ⟨_, _⟩ | ⟨_, _⟩ <;> simp [Fin.ext_iff] at hx ⊢ <;> omega
    · let j' : Fin 2 := if j = 0 then 1 else 0
      refine Or.inr ⟨.inl (⟨i.val, by omega⟩, ⟨n - 1, by omega⟩),
        .inl (⟨i.val + 1, by omega⟩, ⟨0, by omega⟩), .inr (i, j'), by simp [j'], fun x hx ↦ ?_⟩
      rcases x with ⟨i', k'⟩ | ⟨i', j''⟩
      · have h := (graphH5_adj_inr_inl m n (i, j) (i', k')).mp hx; dsimp at h
        simp only [Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff]; omega
      · have h := (graphH5_adj_inr_inr m n (i, j) (i', j'')).mp hx; dsimp at h
        have hj' : j.val ≠ j'.val := by fin_cases j <;> simp [j']
        have := j.isLt; have := j'.isLt; have := j''.isLt
        simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff]; omega

private lemma inspp_graphH5_ge_aux : ∀ m : ℕ, 1 ≤ m → ∀ n : ℕ, 3 ≤ n →
    m ≤ inspp (graphH5 m n) := by
  intro m; induction m using Nat.strong_induction_on with | ind m ih =>
    intro hm n hn
    rcases eq_or_lt_of_le hm with rfl | hm2
    · obtain ⟨fam, hcard, hpart⟩ := exists_isInducedSPPartition_card_eq_inspp (graphH5 1 n)
      rw [isInducedPartition_familySP_iff] at hpart
      obtain ⟨S, hS, _⟩ := hpart.1.2 (.inl (⟨0, Nat.zero_lt_one⟩, ⟨0, by omega⟩))
      exact hcard ▸ Finset.card_pos.mpr ⟨S, hS⟩
    rcases eq_or_lt_of_le (show 2 ≤ m from hm2) with rfl | hm3
    · obtain ⟨fam, hcard, hpart⟩ := exists_isInducedSPPartition_card_eq_inspp (graphH5 2 n)
      rw [isInducedPartition_familySP_iff] at hpart
      by_contra! hlt; have hcard1 : fam.card ≤ 1 := by omega
      obtain ⟨S, hS, _⟩ := hpart.1.2 (.inr (0, 0))
      have hmem : ∀ v, v ∈ S := fun v ↦ let ⟨T, hT, hv⟩ := hpart.1.2 v
        (Finset.card_le_one.mp hcard1 T hT S hS) ▸ hv
      exact not_bipartite_of_triangle (G := (graphH5 2 n).induce S)
        (a := ⟨.inl (⟨0, by omega⟩, ⟨n - 1, by omega⟩), hmem _⟩)
        (b := ⟨.inr (0, 0), hmem _⟩) (c := ⟨.inr (0, 1), hmem _⟩)
        (by rw [induce_adj, graphH5_adj_inl_inr]; left; exact ⟨by simp, by dsimp; omega⟩)
        (by rw [induce_adj, graphH5_adj_inr_inr]; exact ⟨rfl, by decide⟩)
        (by rw [induce_adj, graphH5_adj_inl_inr]; left; exact ⟨by simp, by dsimp; omega⟩)
        (hpart.1.1 S hS).isBipartite
    · obtain ⟨fam, hcard, hpart⟩ := exists_isInducedSPPartition_card_eq_inspp (graphH5 m n)
      rw [isInducedPartition_familySP_iff] at hpart
      by_cases hpair : ∃ P ∈ fam, ∃ i : Fin (m - 1), .inr (i, 0) ∈ P ∧ .inr (i, 1) ∈ P
      · obtain ⟨P, hP_mem, i, hi0, hi1⟩ := hpair
        have hP_path := isInducedPathSet_of_isInducedSPSet_of_clawFree
          (graphH5_clawFree hn) (hpart.1.1 P hP_mem)
        have hsame : ∀ w, w ≠ .inr (i, 0) → w ≠ .inr (i, 1) →
            ((graphH5 m n).Adj (.inr (i, 0)) w ↔ (graphH5 m n).Adj (.inr (i, 1)) w) := by
          rintro (_ | ⟨_, j'⟩) hw0 hw1; · simp
          · simp only [graphH5_adj_inr_inr]; constructor <;> rintro ⟨rfl, _⟩ <;> exfalso <;>
              fin_cases j' <;> first | exact hw0 rfl | exact hw1 rfl
        have hP_eq : P = {.inr (i, 0), .inr (i, 1)} := Set.Subset.antisymm (fun z hz ↦ by
          rcases isInducedPathSet_subset_of_adj_common hP_path hi0 hi1
              (fun h ↦ absurd (Prod.mk.inj (Sum.inr.inj h)).2 (by decide)) (c := none) (by simp)
              (fun w hw hw0 hw1 _ hadj ↦ not_bipartite_of_triangle
                (a := (⟨.inr (i, 0), hi0⟩ : P)) (b := ⟨.inr (i, 1), hi1⟩) (c := ⟨w, hw⟩)
                (by simp) (hadj.elim (hsame w hw0 hw1).mp id) (hadj.elim id (hsame w hw0 hw1).mpr)
                (hpart.1.1 P hP_mem).isBipartite) z hz with
              rfl | rfl | ⟨_, h, _⟩ <;> [exact Or.inl rfl; exact Or.inr rfl; cases h])
          (fun _ hz ↦ hz.elim (fun h ↦ h ▸ hi0) (fun h ↦ (Set.mem_singleton_iff.mp h) ▸ hi1))
        let Urem : Set ((Fin m × Fin n) ⊕ (Fin (m - 1) × Fin 2)) := Set.univ \ P
        let fam' : Finset (Set Urem) := (fam.erase P).image (fun S ↦ Subtype.val ⁻¹' S)
        have hpart' : IsInducedPartition ((graphH5 m n).induce Urem) familySP fam' := by
          rw [isInducedPartition_familySP_iff, isVertexPartitionBy_iff, isVertexCoverBy_iff]
          refine ⟨⟨fun T hT ↦ ?_, fun x ↦ ?_⟩, fun T₁ hT₁ T₂ hT₂ hne ↦ ?_⟩
          · obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hT
            obtain ⟨hSP, hSm⟩ := Finset.mem_erase.mp hS
            have hsub : S ⊆ Urem := fun x hx ↦
              ⟨Set.mem_univ x, fun hxP ↦ Set.disjoint_left.mp (hpart.2 hSm hP_mem hSP) hx hxP⟩
            rw [← Embedding.isInducedSPSet_image_iff (Embedding.induce (G := graphH5 m n) Urem),
              show (Embedding.induce (G := graphH5 m n) Urem) '' (Subtype.val ⁻¹' S) = S from
                Set.ext fun x ↦ ⟨fun ⟨_, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, hsub hx⟩, hx, rfl⟩⟩]
            exact hpart.1.1 S hSm
          · obtain ⟨S, hS, hxS⟩ := hpart.1.2 x.1
            exact ⟨_, Finset.mem_image_of_mem _
              (Finset.mem_erase.mpr ⟨fun h ↦ x.2.2 (h ▸ hxS), hS⟩), hxS⟩
          · obtain ⟨S₁, hS₁, rfl⟩ := Finset.mem_image.mp hT₁
            obtain ⟨S₂, hS₂, rfl⟩ := Finset.mem_image.mp hT₂
            exact Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ Set.disjoint_left.mp
              (hpart.2 (Finset.mem_of_mem_erase hS₁) (Finset.mem_of_mem_erase hS₂)
                (fun h ↦ hne (congrArg (Subtype.val ⁻¹' ·) h))) hx₁ hx₂
        have hle_rem : inspp ((graphH5 m n).induce Urem) + 1 ≤ fam.card := by
          have := (inspp_le_of_isInducedPartition hpart').trans Finset.card_image_le
          have := Finset.card_erase_add_one hP_mem; omega
        have hUrem_inr : ∀ i' j', (.inr (i', j') : _) ∈ Urem ↔ i' ≠ i := fun i' j' ↦
          ⟨fun h heq ↦ h.2 (by subst heq; rw [hP_eq]; fin_cases j' <;> simp),
           fun hne ↦ ⟨Set.mem_univ _, fun hmem ↦ by
             rw [hP_eq] at hmem; rcases hmem with h | h <;>
               exact hne (Prod.mk.inj (Sum.inr.inj h)).1⟩⟩
        let m₁ := i.val + 1; let m₂ := m - (i.val + 1)
        have hm₁₂ : m₁ + m₂ = m := by dsimp [m₁, m₂]; omega
        let A : Set Urem :=
          {v | match v.1 with | .inl (i', _) => i'.val < m₁ | .inr (i', _) => i'.val + 1 < m₁}
        let B : Set Urem :=
          {v | match v.1 with | .inl (i', _) => m₁ ≤ i'.val | .inr (i', _) => m₁ ≤ i'.val}
        have hdisjAB : Disjoint A B := Set.disjoint_left.mpr fun v hvA hvB ↦ by
          rcases v with ⟨⟨_, _⟩ | ⟨_, _⟩, _⟩ <;> dsimp [A, B] at hvA hvB <;> omega
        have hunivAB : A ∪ B = Set.univ := by
          ext ⟨⟨i', k'⟩ | ⟨i', j'⟩, hvU⟩; · simp [A, B]; omega
          · have := Fin.val_ne_of_ne ((hUrem_inr i' j').mp hvU); simp [A, B, m₁]; omega
        have hnoCross : ∀ u ∈ A, ∀ v ∈ B, ¬ ((graphH5 m n).induce Urem).Adj u v := by
          rintro ⟨⟨_, _⟩ | ⟨_, _⟩, _⟩ hu ⟨⟨_, _⟩ | ⟨_, _⟩, _⟩ hv hadj <;>
            simp only [induce_adj, graphH5_adj_inl_inl, graphH5_adj_inl_inr,
              graphH5_adj_inr_inl, graphH5_adj_inr_inr] at hadj <;> dsimp [A, B, m₁] at hu hv <;>
            first | (rw [hadj.1] at hu; omega) | omega
        let isoL : (((graphH5 m n).induce Urem).induce A) ≃g graphH5 m₁ n :=
          { toFun := fun
              | ⟨⟨.inl (i', k'), _⟩, hA⟩ => .inl (⟨i'.val, hA⟩, k')
              | ⟨⟨.inr (i', j'), _⟩, hA⟩ => .inr (⟨i'.val, by dsimp [A] at hA; omega⟩, j')
            invFun := fun
              | .inl (i', k') => ⟨⟨.inl (⟨i'.val, by have := i'.isLt; omega⟩, k'),
                  ⟨Set.mem_univ _, by rw [hP_eq]; rintro (h | h) <;> cases h⟩⟩, i'.isLt⟩
              | .inr (i', j') => ⟨⟨.inr (⟨i'.val, by have := i'.isLt; omega⟩, j'),
                  (hUrem_inr _ _).mpr (Fin.ne_of_val_ne <| by
                    have hi' := i'.isLt; dsimp [m₁] at hi' ⊢; omega)⟩,
                  by dsimp [A]; have := i'.isLt; omega⟩
            left_inv := by rintro ⟨⟨⟨_, _⟩ | ⟨_, _⟩, _⟩, _⟩ <;> rfl
            right_inv := by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> rfl
            map_rel_iff' := by
              rintro ⟨⟨⟨_, _⟩ | ⟨_, _⟩, _⟩, _⟩ ⟨⟨⟨_, _⟩ | ⟨_, _⟩, _⟩, _⟩ <;>
                rw [induce_adj, induce_adj] <;> dsimp <;> simp only [graphH5_adj_inl_inl,
                  graphH5_adj_inl_inr, graphH5_adj_inr_inl, graphH5_adj_inr_inr, Fin.ext_iff] }
        let isoR : (((graphH5 m n).induce Urem).induce B) ≃g graphH5 m₂ n :=
          { toFun := fun
              | ⟨⟨.inl (i', k'), _⟩, hB⟩ => .inl (⟨i'.val - m₁, by dsimp [B] at hB; omega⟩, k')
              | ⟨⟨.inr (i', j'), _⟩, hB⟩ => .inr (⟨i'.val - m₁, by dsimp [B] at hB; omega⟩, j')
            invFun := fun
              | .inl (i', k') => ⟨⟨.inl (⟨m₁ + i'.val, by have := i'.isLt; omega⟩, k'),
                  ⟨Set.mem_univ _, by rw [hP_eq]; rintro (h | h) <;> cases h⟩⟩, by simp [B]⟩
              | .inr (i', j') => ⟨⟨.inr (⟨m₁ + i'.val, by have := i'.isLt; omega⟩, j'),
                  (hUrem_inr _ _).mpr (Fin.ne_of_val_ne (by dsimp [m₁]; omega))⟩, by simp [B]⟩
            left_inv := by
              rintro ⟨⟨⟨_, _⟩ | ⟨_, _⟩, _⟩, hB⟩ <;> dsimp [B] at hB <;>
                refine Subtype.ext (Subtype.ext ?_)
              · exact congrArg Sum.inl (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
              · exact congrArg Sum.inr (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
            right_inv := by
              rintro (⟨_, _⟩ | ⟨_, _⟩)
              · exact congrArg Sum.inl (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
              · exact congrArg Sum.inr (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
            map_rel_iff' := by
              have heq : ∀ {a b : ℕ}, m₁ ≤ a → m₁ ≤ b →
                  (a - m₁ = b - m₁ ↔ a = b) ∧ (a - m₁ = b - m₁ + 1 ↔ a = b + 1) :=
                fun _ _ ↦ ⟨by omega, by omega⟩
              rintro ⟨⟨⟨i₁, k₁⟩ | ⟨i₁, j₁⟩, _⟩, hB₁⟩ ⟨⟨⟨i₂, k₂⟩ | ⟨i₂, j₂⟩, _⟩, hB₂⟩ <;>
                dsimp [B] at hB₁ hB₂ <;> rw [induce_adj, induce_adj] <;> dsimp
              · simp only [graphH5_adj_inl_inl, Fin.ext_iff, (heq hB₁ hB₂).1]
              · simp only [graphH5_adj_inl_inr, (heq hB₁ hB₂).1, (heq hB₁ hB₂).2]
              · simp only [graphH5_adj_inr_inl, (heq hB₂ hB₁).1, (heq hB₂ hB₁).2]
              · simp only [graphH5_adj_inr_inr, Fin.ext_iff, (heq hB₁ hB₂).1] }
        have hadd := inspp_eq_add_of_no_cross_edges hdisjAB hunivAB hnoCross
        rw [Iso.inspp_eq isoL, Iso.inspp_eq isoR] at hadd
        have := ih m₁ (by omega) (by omega) n hn; have := ih m₂ (by omega) (by omega) n hn
        omega
      · push Not at hpair
        rw [← hcard]
        refine (inspp_graphH4_ge (by omega) hn).trans (inspp_le_of_isInducedPartition ?_)
        rw [isInducedPartition_familySP_iff, isVertexPartitionBy_iff, isVertexCoverBy_iff]
        refine ⟨⟨fun S hS ↦ ?_, hpart.1.2⟩, hpart.2⟩
        have hiso : (graphH4 m n).induce S ≃g (graphH5 m n).induce S :=
          { toEquiv := Equiv.refl S
            map_rel_iff' := fun {u v} ↦ by
              change (graphH5 m n).Adj u.1 v.1 ↔ (graphH4 m n).Adj u.1 v.1
              rcases u with ⟨⟨_, _⟩ | ⟨i₁, j₁⟩, huS⟩ <;>
                rcases v with ⟨⟨_, _⟩ | ⟨i₂, j₂⟩, hvS⟩ <;> first
                | (simp; done)
                | (simp only [graphH5_adj_inr_inr, not_graphH4_adj_inr_inr, ne_eq, iff_false,
                     not_and, Decidable.not_not]
                   intro hi; subst hi; by_contra hjne; fin_cases j₁ <;> fin_cases j₂ <;> first
                     | exact hjne rfl
                     | exact hpair S hS i₁ huS hvS | exact hpair S hS i₁ hvS huS) }
        rcases hpart.1.1 S hS with ⟨k, ⟨e⟩⟩ | ⟨k, hk, ⟨e⟩⟩ <;>
          [exact Or.inl ⟨k, ⟨hiso.trans e⟩⟩; exact Or.inr ⟨k, hk, ⟨hiso.trans e⟩⟩]

/-- Lemma 4.2(5): For `2 ≤ m` and `3 ≤ n`, $\mathrm{inspp}(H^{(5)}_{m,n}) \ge m$. -/
theorem inspp_graphH5_ge {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n) :
    m ≤ inspp (graphH5 m n) := inspp_graphH5_ge_aux m (by omega) n hn

end Lemma42

/-! ### 4. Small Connected Induced Subgraphs Embed into $F^{(i)}_n$ -/

section SmallSubgraphs

private lemma isIndContained_twoBranch_of_chain {C C_F : Type*} {n : ℕ} (hn : 3 ≤ n) (tri : Bool)
    {G : SimpleGraph ((Fin n × Fin n) ⊕ C)} {F : SimpleGraph (C_F ⊕ (Bool × Fin n))}
    (blk : C → Fin (n - 1)) (tag : C → C_F) (p_conn : C_F → Prop)
    (hG_ll : ∀ p q, G.Adj (.inl p) (.inl q) ↔
      (p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) ∨
      (tri = true ∧ ((p.1.val + 1 = q.1.val ∧ p.2.val + 1 = n ∧ q.2.val = 0) ∨
        (q.1.val + 1 = p.1.val ∧ q.2.val + 1 = n ∧ p.2.val = 0))))
    (hG_lr : ∀ p c, G.Adj (.inl p) (.inr c) ↔
      p_conn (tag c) ∧ ((p.1.val = (blk c).val ∧ p.2.val + 1 = n) ∨
        (p.1.val = (blk c).val + 1 ∧ p.2.val = 0)))
    (hG_rr_blk : ∀ c₁ c₂, G.Adj (.inr c₁) (.inr c₂) → blk c₁ = blk c₂)
    (hF_rr : ∀ p q, F.Adj (.inr p) (.inr q) ↔
      (p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) ∨
      (tri = true ∧ p.1 ≠ q.1 ∧ p.2.val = 0 ∧ q.2.val = 0))
    (hF_lr : ∀ d p, F.Adj (.inl d) (.inr p) ↔ p_conn d ∧ p.2.val = 0)
    (hG_rr_adj : ∀ a : Fin (n - 1), ∀ c₁ c₂ : C, blk c₁ = a → blk c₂ = a →
      (G.Adj (.inr c₁) (.inr c₂) ↔ F.Adj (.inl (tag c₁)) (.inl (tag c₂))))
    (htag_inj : ∀ a : Fin (n - 1), ∀ c₁ c₂ : C,
      blk c₁ = a → blk c₂ = a → tag c₁ = tag c₂ → c₁ = c₂)
    {W : Type*} [Finite W] {A : SimpleGraph W} (hconn : A.Connected)
    (hcard : Nat.card W ≤ n) (hsub : A ⊴ G) : A ⊴ F := by
  obtain ⟨f⟩ := hsub
  let step (u v : (Fin n × Fin n) ⊕ C) : Prop :=
    chainCoord blk u ≤ chainCoord blk v + 2 ∧ chainCoord blk v ≤ chainCoord blk u + 2 ∧
    (chainCoord blk u + 2 = chainCoord blk v → (chainCoord blk u + 1) % (n + 1) = n) ∧
    (chainCoord blk v + 2 = chainCoord blk u → (chainCoord blk v + 1) % (n + 1) = n)
  have hlr_step : ∀ p c, G.Adj (.inl p) (.inr c) → step (.inl p) (.inr c) := fun ⟨i, k⟩ c huv ↦ by
    rcases ((hG_lr (i, k) c).mp huv).2 with ⟨hi, _⟩ | ⟨hi, _⟩ <;>
      simp only [step, chainCoord] <;> [rw [hi]; rw [hi]] <;>
      exact ⟨by nlinarith, by nlinarith, fun _ ↦ by nlinarith, fun _ ↦ by nlinarith⟩
  have hmod : ∀ a b : ℕ, b + 1 = n → (a * (n + 1) + b + 1) % (n + 1) = n := fun a b hb ↦
    (show a * (n + 1) + b + 1 = a * (n + 1) + n by omega) ▸ nat_mul_add_mod_eq (Nat.lt_succ_self n)
  have hstep : ∀ u v, G.Adj u v → step u v := by
    rintro (⟨i₁, k₁⟩ | c₁) (⟨i₂, k₂⟩ | c₂) huv
    · rw [hG_ll] at huv; dsimp at huv; simp only [step, chainCoord]
      rcases huv with ⟨hii, hk⟩ | ⟨_, ⟨hi, hk₁, _⟩ | ⟨hi, hk₂, _⟩⟩
      · rw [hii]; exact ⟨by omega, by omega, fun _ ↦ by omega, fun _ ↦ by omega⟩
      · exact ⟨by nlinarith, by nlinarith, fun _ ↦ hmod _ _ hk₁, fun _ ↦ by nlinarith⟩
      · exact ⟨by nlinarith, by nlinarith, fun _ ↦ by nlinarith, fun _ ↦ hmod _ _ hk₂⟩
    · exact hlr_step _ _ huv
    · have h := hlr_step _ _ huv.symm; exact ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩
    · have h := hG_rr_blk c₁ c₂ huv; simp only [step, chainCoord, h]; omega
  obtain ⟨a, ⟨fa⟩⟩ := exists_zone_embedding blk (by omega) (by omega) hstep hconn hcard f
  let toF : chainZone blk a → C_F ⊕ (Bool × Fin n) := fun
    | ⟨.inl (i, k), _⟩ => if i.val = a.val then .inr (false, k.rev) else .inr (true, k)
    | ⟨.inr c, _⟩ => .inl (tag c)
  have htoF_inj : Function.Injective toF := by
    rintro ⟨⟨i₁, k₁⟩ | c₁, h₁⟩ ⟨⟨i₂, k₂⟩ | c₂, h₂⟩ heq <;> dsimp only [toF] at heq
    · have hz1 := row_eq_of_mem_chainZone_inl h₁; have hz2 := row_eq_of_mem_chainZone_inl h₂
      split_ifs at heq with hi1 hi2 hi2 <;> simp only [Sum.inr.injEq, Prod.mk.injEq,
        Bool.false_eq_true, Bool.true_eq_false, false_and] at heq
      · exact Subtype.ext (congrArg Sum.inl (Prod.ext (Fin.ext (hi1.trans hi2.symm))
          (Fin.rev_injective heq.2)))
      · exact Subtype.ext (congrArg Sum.inl (Prod.ext
          (Fin.ext ((hz1.resolve_left hi1).trans (hz2.resolve_left hi2).symm)) heq.2))
    · split_ifs at heq
    · split_ifs at heq
    · exact Subtype.ext (congrArg Sum.inr (htag_inj a c₁ c₂
        (blk_eq_of_mem_chainZone_inr (by omega) h₁)
        (blk_eq_of_mem_chainZone_inr (by omega) h₂) (Sum.inl.inj heq)))
  have hinl_inr : ∀ i₁ k₁ h₁ c₂ h₂, F.Adj (toF ⟨.inl (i₁, k₁), h₁⟩) (toF ⟨.inr c₂, h₂⟩) ↔
      (G.induce (chainZone blk a)).Adj ⟨.inl (i₁, k₁), h₁⟩ ⟨.inr c₂, h₂⟩ := by
    intro i₁ k₁ h₁ c₂ h₂
    have hz1 := row_eq_of_mem_chainZone_inl h₁
    have hb2 := blk_eq_of_mem_chainZone_inr (by omega) h₂
    dsimp only [toF]; rw [induce_adj, hG_lr, hb2, F.adj_comm]
    split_ifs with hi1 <;> simp only [hF_lr, Fin.val_rev]
    · have := k₁.isLt; constructor <;> rintro ⟨hp, h⟩ <;>
        [exact ⟨hp, Or.inl ⟨hi1, by omega⟩⟩; exact ⟨hp, by rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> omega⟩]
    · have hi1' := hz1.resolve_left hi1; constructor <;> rintro ⟨hp, h⟩ <;>
        [exact ⟨hp, Or.inr ⟨hi1', h⟩⟩; exact ⟨hp, by rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> omega⟩]
  have hinl_cross : ∀ i₁ k₁ i₂ k₂ (_ : .inl (i₂, k₂) ∈ chainZone blk a),
      i₁.val = a.val → i₂.val ≠ a.val →
      (F.Adj (.inr (false, k₁.rev)) (.inr (true, k₂)) ↔ G.Adj (.inl (i₁, k₁)) (.inl (i₂, k₂))) := by
    intro i₁ k₁ i₂ k₂ h₂ hi1 hi2
    have hi2' := (row_eq_of_mem_chainZone_inl h₂).resolve_left hi2
    have := k₁.isLt; have := k₂.isLt; rw [hG_ll, hF_rr]; simp only [Fin.val_rev, Fin.ext_iff]
    cases tri
    · simp only [Bool.false_eq_true, false_and, or_false]
      exact ⟨False.elim, fun ⟨h1, _⟩ ↦ by omega⟩
    · simp only [ne_eq, Bool.false_eq_true, not_false_eq_true, true_and, false_and, false_or]
      exact ⟨fun ⟨_, h2⟩ ↦ Or.inr (Or.inl ⟨by omega, by omega, h2⟩),
        by rintro (⟨_, _⟩ | ⟨_, _, h3⟩ | ⟨_, _⟩) <;> [omega; exact ⟨by omega, h3⟩; omega]⟩
  let ψ : G.induce (chainZone blk a) ↪g F :=
    { toFun := toF, inj' := htoF_inj, map_rel_iff' := by
        rintro ⟨⟨i₁, k₁⟩ | c₁, h₁⟩ ⟨⟨i₂, k₂⟩ | c₂, h₂⟩
        · have hz1 := row_eq_of_mem_chainZone_inl h₁; have hz2 := row_eq_of_mem_chainZone_inl h₂
          dsimp only [RelEmbedding.coe_mk, Function.Embedding.coeFn_mk, toF]; rw [induce_adj]
          split_ifs with hi1 hi2 hi2
          · rw [hG_ll, hF_rr]; simp only [Fin.val_rev, Fin.ext_iff]
            have := k₁.isLt; have := k₂.isLt
            refine ⟨fun h ↦ Or.inl ⟨hi1.trans hi2.symm, ?_⟩, fun h ↦ Or.inl ⟨trivial, ?_⟩⟩ <;>
              rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> first | omega | exact absurd rfl h.1
          · exact hinl_cross _ _ _ _ h₂ hi1 hi2
          · rw [F.adj_comm, G.adj_comm]; exact hinl_cross _ _ _ _ h₁ hi2 hi1
          · have hi1' := hz1.resolve_left hi1; have hi2' := hz2.resolve_left hi2
            rw [hG_ll, hF_rr]; simp only [Fin.ext_iff]
            refine ⟨fun h ↦ Or.inl ⟨hi1'.trans hi2'.symm, ?_⟩,
              fun h ↦ Or.inl ⟨trivial, ?_⟩⟩ <;> rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;>
              first | exact h | exact absurd rfl h.1 | (rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
        · exact hinl_inr i₁ k₁ h₁ c₂ h₂
        · rw [F.adj_comm, SimpleGraph.adj_comm (G := G.induce _)]; exact hinl_inr i₂ k₂ h₂ c₁ h₁
        · exact (hG_rr_adj a c₁ c₂ (blk_eq_of_mem_chainZone_inr (by omega) h₁)
            (blk_eq_of_mem_chainZone_inr (by omega) h₂)).symm }
  exact ⟨ψ.comp fa⟩

/-- Every connected induced subgraph of $H^{(1)}_{n,n}$ on at most `n` vertices (`3 ≤ n`) embeds
as an induced subgraph of $F^{(1)}_n$. -/
theorem isIndContained_graphF1_of_isIndContained_graphH1 {W : Type*} [Finite W]
    {A : SimpleGraph W} {n : ℕ} (hn : 3 ≤ n) (hconn : A.Connected)
    (hcard : Nat.card W ≤ n) (hsub : A ⊴ graphH1 n n) : A ⊴ graphF1 n :=
  isIndContained_twoBranch_of_chain hn false Prod.fst Prod.snd (· = false)
    (fun p q ↦ (graphH1_adj_inl_inl n n p q).trans (by simp)) (graphH1_adj_inl_inr n n)
    (fun _ _ h ↦ ((graphH1_adj_inr_inr n n _ _).mp h).1)
    (fun p q ↦ (graphF1_adj_inr_inr n p q).trans (by simp)) (graphF1_adj_inl_inr n)
    (fun _ _ _ h1 h2 ↦ by simp [graphH1_adj_inr_inr, graphF1_adj_inl_inl, h1, h2])
    (fun _ _ _ h1 h2 h3 ↦ Prod.ext (h1.trans h2.symm) h3) hconn hcard hsub

/-- Every connected induced subgraph of $H^{(2)}_{n,n}$ on at most `n` vertices (`3 ≤ n`) embeds
as an induced subgraph of $F^{(2)}_n$. -/
theorem isIndContained_graphF2_of_isIndContained_graphH2 {W : Type*} [Finite W]
    {A : SimpleGraph W} {n : ℕ} (hn : 3 ≤ n) (hconn : A.Connected)
    (hcard : Nat.card W ≤ n) (hsub : A ⊴ graphH2 n n) : A ⊴ graphF2 n := by
  let e₂ : Unit ⊕ (Bool × Fin n) ≃ FOneAttachVert n :=
    { toFun := fun | .inl () => none | .inr p => some p
      invFun := fun | none => .inl () | some p => .inr p
      left_inv := by rintro (_ | _) <;> rfl, right_inv := by rintro (_ | _) <;> rfl }
  have hsub₂ : A ⊴ (graphF2 n).comap e₂ := isIndContained_twoBranch_of_chain hn true id
    (fun _ ↦ ()) (fun _ ↦ True) (fun p q ↦ (graphH2_adj_inl_inl n n p q).trans (by simp))
    (fun p c ↦ (graphH2_adj_inl_inr n n p c).trans (by simp [id]))
    (fun _ _ h ↦ False.elim (not_graphH2_adj_inr_inr n n _ _ h))
    (fun p q ↦ by rw [comap_adj]; dsimp [e₂]; rw [graphF2_adj_some_some]; tauto)
    (fun d p ↦ by simp [e₂]) (fun _ _ _ _ _ ↦ by simp [e₂])
    (fun _ _ _ h1 h2 _ ↦ h1.trans h2.symm) hconn hcard hsub
  exact hsub₂.trans ⟨⟨e₂.toEmbedding, fun {_ _} ↦ Iff.rfl⟩⟩

/-- Every connected induced subgraph of $H^{(3)}_{n,n}$ on at most `n` vertices (`3 ≤ n`) embeds
as an induced subgraph of $F^{(3)}_n$. -/
theorem isIndContained_graphF3_of_isIndContained_graphH3 {W : Type*} [Finite W]
    {A : SimpleGraph W} {n : ℕ} (hn : 3 ≤ n) (hconn : A.Connected)
    (hcard : Nat.card W ≤ n) (hsub : A ⊴ graphH3 n n) : A ⊴ graphF3 n :=
  isIndContained_twoBranch_of_chain hn false Prod.fst Prod.snd (fun _ ↦ True)
    (fun p q ↦ (graphH3_adj_inl_inl n n p q).trans (by simp)) (fun _ _ ↦ by simp)
    (fun _ _ h ↦ False.elim (by simp at h)) (fun p q ↦ (graphF3_adj_inr_inr n p q).trans (by simp))
    (fun _ _ ↦ by simp) (fun _ _ _ _ _ ↦ by simp)
    (fun _ _ _ h1 h2 h3 ↦ Prod.ext (h1.trans h2.symm) h3) hconn hcard hsub

/-- Every connected induced subgraph of $H^{(4)}_{n,n}$ on at most `n` vertices (`3 ≤ n`) embeds
as an induced subgraph of $F^{(4)}_n$. -/
theorem isIndContained_graphF4_of_isIndContained_graphH4 {W : Type*} [Finite W]
    {A : SimpleGraph W} {n : ℕ} (hn : 3 ≤ n) (hconn : A.Connected)
    (hcard : Nat.card W ≤ n) (hsub : A ⊴ graphH4 n n) : A ⊴ graphF4 n :=
  isIndContained_twoBranch_of_chain hn false Prod.fst
    (fun c : Fin (n - 1) × Fin 2 ↦ decide (c.2.val = 1)) (fun _ ↦ True)
    (fun p q ↦ (graphH4_adj_inl_inl n n p q).trans (by simp)) (fun _ _ ↦ by simp)
    (fun _ _ h ↦ False.elim (by simp at h)) (fun p q ↦ (graphF4_adj_inr_inr n p q).trans (by simp))
    (fun _ _ ↦ by simp) (fun _ _ _ _ _ ↦ by simp)
    (fun _ ⟨_, j₁⟩ ⟨_, j₂⟩ h1 h2 h3 ↦ Prod.ext (h1.trans h2.symm)
      (by dsimp at h3; fin_cases j₁ <;> fin_cases j₂ <;> simp_all))
    hconn hcard hsub

/-- Every connected induced subgraph of $H^{(5)}_{n,n}$ on at most `n` vertices (`3 ≤ n`) embeds
as an induced subgraph of $F^{(5)}_n$. -/
theorem isIndContained_graphF5_of_isIndContained_graphH5 {W : Type*} [Finite W]
    {A : SimpleGraph W} {n : ℕ} (hn : 3 ≤ n) (hconn : A.Connected)
    (hcard : Nat.card W ≤ n) (hsub : A ⊴ graphH5 n n) : A ⊴ graphF5 n :=
  isIndContained_twoBranch_of_chain hn false Prod.fst
    (fun c : Fin (n - 1) × Fin 2 ↦ decide (c.2.val = 1)) (fun _ ↦ True)
    (fun p q ↦ (graphH5_adj_inl_inl n n p q).trans (by simp)) (fun _ _ ↦ by simp)
    (fun _ _ h ↦ ((graphH5_adj_inr_inr n n _ _).mp h).1)
    (fun p q ↦ (graphF5_adj_inr_inr n p q).trans (by simp)) (fun _ _ ↦ by simp)
    (fun _ ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h1 h2 ↦ by
      dsimp at h1 h2; simp only [graphH5_adj_inr_inr, graphF5_adj_inl_inl]; rw [h1, h2]
      fin_cases j₁ <;> fin_cases j₂ <;> simp)
    (fun _ ⟨_, j₁⟩ ⟨_, j₂⟩ h1 h2 h3 ↦ Prod.ext (h1.trans h2.symm)
      (by dsimp at h3; fin_cases j₁ <;> fin_cases j₂ <;> simp_all))
    hconn hcard hsub

end SmallSubgraphs

end Papers.arxiv_2205_14466
