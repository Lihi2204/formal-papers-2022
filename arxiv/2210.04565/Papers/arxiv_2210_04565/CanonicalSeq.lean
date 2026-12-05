module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elod P. Csirmaz, Laszlo Csirmaz, "Data
   Synchronization: A Complete Theoretical Solution for Filesystems", arXiv:2210.04565 (v1),
   https://arxiv.org/abs/2210.04565. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2210_04565.SeqPairs

/-!
# Canonical Command Sequences and Syntactical Characterization

This module formalizes Section 4.1 (Definition 2, Proposition 3, and Theorem 1) of Elod P. Csirmaz
and Laszlo Csirmaz, *Data Synchronization: A Complete Theoretical Solution for Filesystems*
(`arXiv:2210.04565v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2210.04565».IsCanonicalSeq`, `prop3_exists_canonical`: canonical command
  sequences and reduction of any non-breaking sequence to a canonical extension.
- `Papers.«arxiv-2210.04565».HonorsExecOrder`, `ChainConnected`, `ExecConnected`,
  `ExecConnectedSeq`: syntactical properties of honoring `≪` and `≪`-connectivity.
- `Papers.«arxiv-2210.04565».thm_canonical`: complete syntactical characterization of canonical
  sequences.

## Source correspondence

- `def:canonical` (`data-sync.tex:794-802`): `IsCanonicalSeq`.
- `prop:3` (`data-sync.tex:811-817`): `prop3_exists_canonical`.
- Unlabelled definition (`data-sync.tex:843-854`): `HonorsExecOrder`, `ChainConnected`,
  `ExecConnected`, `ExecConnectedSeq`.
- `thm:canonical` (`data-sync.tex:856-864`): `thm_canonical`.
-/

namespace Papers.arxiv_2210_04565

public section

variable {N F : Type*} (ns : Namespace N)

/-! ### 1. Canonical Sequences and Reduction (`def:canonical`, `prop:3`) -/

/-- Definition 2: A command sequence is canonical if it contains no null commands, acts on pairwise
distinct nodes, and is non-breaking. -/
def IsCanonicalSeq (α : List (Cmd N F)) : Prop :=
  (∀ σ ∈ α, ¬ σ.IsNull) ∧ (α.map Cmd.node).Nodup ∧ NonBreaking ns α

theorem isCanonicalSeq_def (α : List (Cmd N F)) :
    IsCanonicalSeq ns α ↔
      (∀ σ ∈ α, ¬ σ.IsNull) ∧ (α.map Cmd.node).Nodup ∧ NonBreaking ns α := Iff.rfl

private theorem filter_nonNull (α : List (Cmd N F)) :
    ∃ α' : List (Cmd N F), α'.length ≤ α.length ∧
      (∀ σ ∈ α', ¬ σ.IsNull) ∧ SemLe ns α α' := by
  classical
  induction α with
  | nil => exact ⟨[], Nat.le_refl 0, fun _ h ↦ (List.not_mem_nil h).elim, semLe_refl ns []⟩
  | cons σ rest ih =>
    obtain ⟨rest', hlen, hnn, hle⟩ := ih
    by_cases hσ : σ.IsNull
    · refine ⟨rest', Nat.le_succ_of_le hlen, hnn, ?_⟩
      rw [semLe_def]
      intro Φ Ψ h
      rw [applySeq_cons, Option.bind_eq_some_iff] at h
      obtain ⟨Φ₁, h1, h2⟩ := h
      have h1' : applySeq ns [σ] Φ = some Φ₁ := by rw [applySeq_singleton]; exact h1
      have hnil := (semLe_def ns [σ] [] |>.mp ((isNull_iff_semLe_nil ns σ).mp hσ)) Φ Φ₁ h1'
      rw [applySeq_nil, Option.some.injEq] at hnil
      subst hnil
      exact (semLe_def ns rest rest' |>.mp hle) Φ Ψ h2
    · refine ⟨σ :: rest', Nat.succ_le_succ hlen, ?_, semLe_cons_congr ns hle⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hσ
      · exact hnn x hx'

private theorem nodup_map_iff_forall_idx {α : List (Cmd N F)} :
    (α.map Cmd.node).Nodup ↔
      ∀ i j (hi : i < α.length) (hj : j < α.length), i < j → α[i].node ≠ α[j].node := by
  rw [List.nodup_iff_getElem?_ne_getElem?]
  constructor
  · intro h i j hi hj hij heq
    have hi' : i < (α.map Cmd.node).length := by simp [hi]
    have hj' : j < (α.map Cmd.node).length := by simp [hj]
    apply h i j hij hj'
    simp [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj', heq]
  · intro h i j hij hj' heq
    have hi : i < α.length := Nat.lt_trans hij (by simpa using hj')
    have hj : j < α.length := by simpa using hj'
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
      Option.map_some, Option.some.injEq] at heq
    exact h i j hi hj hij heq

private theorem exists_closest_pair {α : List (Cmd N F)}
    (hdup : ¬ (α.map Cmd.node).Nodup) :
    ∃ d i, 1 ≤ d ∧ ∃ (hid : i + d < α.length), (α[i]'(by omega)).node = α[i + d].node ∧
      ∀ a b (ha : a < b) (hb : b < α.length), b - a < d → α[a].node ≠ α[b].node := by
  classical
  have hex : ∃ d, 1 ≤ d ∧ ∃ i, ∃ (hid : i + d < α.length),
      (α[i]'(by omega)).node = α[i + d].node := by
    by_contra hno
    apply hdup
    rw [nodup_map_iff_forall_idx]
    intro i j hi hj hij heq
    apply hno
    refine ⟨j - i, Nat.sub_pos_of_lt hij, i, by omega, ?_⟩
    simp only [Nat.add_sub_cancel' (Nat.le_of_lt hij), heq]
  let d := Nat.find hex
  obtain ⟨hd1, i, hid, heq⟩ := Nat.find_spec hex
  refine ⟨d, i, hd1, hid, heq, fun a b hab hb hlt heq' ↦ ?_⟩
  have hspec : 1 ≤ b - a ∧ ∃ k, ∃ (hk : k + (b - a) < α.length),
      (α[k]'(by omega)).node = α[k + (b - a)].node :=
    ⟨Nat.sub_pos_of_lt hab, a, by omega,
      by simp only [Nat.add_sub_cancel' (Nat.le_of_lt hab)]; exact heq'⟩
  exact Nat.lt_irrefl d (Nat.lt_of_le_of_lt (Nat.find_min' hex hspec) hlt)

private theorem split_pair_at {α : List (Cmd N F)} {k : Nat} (hk : k + 1 < α.length) :
    α = α.take k ++ [α[k], α[k + 1]] ++ α.drop (k + 2) := by
  have h1 : α.take (k + 1) = α.take k ++ [α[k]] :=
    List.take_succ_eq_append_getElem (by omega)
  have h2 : α.take (k + 2) = α.take (k + 1) ++ [α[k + 1]] :=
    List.take_succ_eq_append_getElem hk
  calc
    α = α.take (k + 2) ++ α.drop (k + 2) := (List.take_append_drop (k + 2) α).symm
    _ = (α.take (k + 1) ++ [α[k + 1]]) ++ α.drop (k + 2) := by rw [h2]
    _ = ((α.take k ++ [α[k]]) ++ [α[k + 1]]) ++ α.drop (k + 2) := by rw [h1]
    _ = α.take k ++ [α[k], α[k + 1]] ++ α.drop (k + 2) := by
      simp only [List.append_assoc, List.cons_append, List.nil_append]

private theorem swap_incomp_at {α : List (Cmd N F)} {k : Nat} (hk : k + 1 < α.length)
    (hcomp : ns.Incomp α[k].node α[k + 1].node) :
    ∃ α' : List (Cmd N F), ∃ (hlen : α'.length = α.length), SemLe ns α α' ∧
      (∀ σ ∈ α', σ ∈ α) ∧
      (∀ j (hj : j < α'.length), α'[j] =
        if j = k then α[k + 1] else if j = k + 1 then α[k] else α[j]'(hlen ▸ hj)) := by
  let pre := α.take k
  let σ := α[k]
  let τ := α[k + 1]
  let post := α.drop (k + 2)
  let α' := pre ++ [τ, σ] ++ post
  have hsplit : α = pre ++ [σ, τ] ++ post := split_pair_at hk
  have hcomm := ((semEquiv_iff_semLe ns [σ, τ] [τ, σ]).mp (comm_of_incomp ns hcomp)).1
  have hle : SemLe ns α α' := by
    rw [hsplit]
    exact semLe_append_right ns (semLe_append_left ns hcomm)
  have hlen : α'.length = α.length := by
    calc α'.length = (pre ++ [τ, σ] ++ post).length := rfl
      _ = (pre ++ [σ, τ] ++ post).length := by simp
      _ = α.length := by rw [← hsplit]
  have hmem : ∀ x ∈ α', x ∈ α := by
    intro x hx
    rw [hsplit]
    simp only [α', List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    tauto
  have hpre_len : pre.length = k := List.length_take_of_le (by omega)
  have hpost_len : post.length = α.length - (k + 2) := List.length_drop
  have hget : ∀ j (hj : j < α'.length), α'[j] =
      if j = k then τ else if j = k + 1 then σ else α[j]'(hlen ▸ hj) := by
    intro j hj
    by_cases hjk : j < k
    · have : j < pre.length := by omega
      simp only [α', List.append_assoc, List.getElem_append_left this]
      have hne1 : j ≠ k := by omega
      have hne2 : j ≠ k + 1 := by omega
      simp [pre, hne1, hne2]
    · by_cases hj_eq : j = k
      · subst hj_eq; simp [α', List.append_assoc, hpre_len]
      · by_cases hj_eq1 : j = k + 1
        · subst hj_eq1; simp [α', List.append_assoc, hpre_len]
        · have hj_ge : k + 2 ≤ j := by omega
          have hpre2 : (pre ++ [τ, σ]).length = k + 2 := by simp [hpre_len]
          have hlen_tot : j < (pre ++ [τ, σ] ++ post).length := by simpa [α'] using hj
          have heq_right : α'[j] = post[j - (k + 2)]'(by omega) := by
            simp only [α']
            rw [List.getElem_append_right (by omega)]
            simp [hpre2]
          simp only [heq_right, post, List.getElem_drop, hj_eq, ↓reduceIte, hj_eq1]
          congr 1; omega
  exact ⟨α', hlen, hle, hmem, fun j hj ↦ hget j hj⟩

private theorem reduce_gap_step : ∀ (d : Nat) (α : List (Cmd N F)),
    NonBreaking ns α →
    (∀ σ ∈ α, ¬ σ.IsNull) →
    ∀ i, 1 ≤ d → ∀ (hid : i + d < α.length), (α[i]'(by omega)).node = α[i + d].node →
      (∀ a b, i ≤ a → ∀ (hab : a < b) (hb : b ≤ i + d), (a, b) ≠ (i, i + d) →
        (α[a]'(by omega)).node ≠ (α[b]'(by omega)).node) →
    ∃ α' : List (Cmd N F), α'.length < α.length ∧
      (∀ σ ∈ α', ¬ σ.IsNull) ∧ SemLe ns α α' := by
  intro d
  induction d with
  | zero => intro α _ _ i hd0; omega
  | succ d' ih_d =>
    intro α hnb hnn i hd1 hid hsame hwin
    by_cases hd0 : d' = 0
    · subst hd0
      have hi1 : i + 1 < α.length := hid
      let pre := α.take i
      let σ := α[i]
      let τ := α[i + 1]
      let post := α.drop (i + 2)
      have hsplit : α = pre ++ [σ, τ] ++ post := split_pair_at hi1
      have hnb_pair : NonBreaking ns [σ, τ] := nonBreaking_sublist_mid ns (hsplit ▸ hnb)
      rcases prop1_same_node ns hsame with ⟨ω, _, hle_pair⟩ | hbrk
      · have hle_pre : SemLe ns α (pre ++ [ω] ++ post) := by
          rw [hsplit]
          exact semLe_append_right ns (semLe_append_left ns hle_pair)
        obtain ⟨α', hlen', hnn', hle'⟩ := filter_nonNull ns (pre ++ [ω] ++ post)
        have hlen_mid : (pre ++ [ω] ++ post).length < α.length := by
          simp [pre, post]; omega
        exact ⟨α', Nat.lt_of_le_of_lt hlen' hlen_mid, hnn', semLe_trans ns hle_pre hle'⟩
      · exact ((breaksAll_iff_not_nonBreaking ns [σ, τ]).mp hbrk hnb_pair).elim
    · have hd2 : 2 ≤ d' + 1 := by omega
      let σ₁ := α[i]
      let τ₁ := α[i + 1]
      let τₖ := α[i + d']
      let σ₂ := α[i + (d' + 1)]
      have hnode_eq : σ₁.node = σ₂.node := hsame
      have hσ₁_nn : ¬ σ₁.IsNull := hnn σ₁ (List.getElem_mem _)
      have hτ₁_nn : ¬ τ₁.IsNull := hnn τ₁ (List.getElem_mem _)
      have hτₖ_nn : ¬ τₖ.IsNull := hnn τₖ (List.getElem_mem _)
      have hσ₂_nn : ¬ σ₂.IsNull := hnn σ₂ (List.getElem_mem _)
      by_cases hswap1 : ns.Incomp σ₁.node τ₁.node
      · obtain ⟨α', hlen', hle_α', hmem', hget'⟩ := swap_incomp_at ns (by omega) hswap1
        have hnb' : NonBreaking ns α' := nonBreaking_of_semLe ns hnb hle_α'
        have hnn' : ∀ σ ∈ α', ¬ σ.IsNull := fun x hx ↦ hnn x (hmem' x hx)
        have hid' : (i + 1) + d' < α'.length := by omega
        have hsame' : (α'[i + 1]'(by omega)).node = α'[i + 1 + d'].node := by
          rw [hget' (i + 1) (by omega), hget' (i + 1 + d') (by omega)]
          simp only [show ¬ i + 1 = i by omega, ↓reduceIte,
            show ¬ i + 1 + d' = i by omega, show ¬ i + 1 + d' = i + 1 by omega]
          simpa [show i + 1 + d' = i + (d' + 1) by omega] using hsame
        have hwin' : ∀ a b, i + 1 ≤ a → ∀ (hab : a < b) (hb : b ≤ i + 1 + d'),
            (a, b) ≠ (i + 1, i + 1 + d') →
            (α'[a]'(by omega)).node ≠ (α'[b]'(by omega)).node := by
          intro a b ha hab hb hne_pair
          rw [hget' a (by omega), hget' b (by omega)]
          simp only [show a ≠ i by omega, ↓reduceIte, show b ≠ i by omega,
            show b ≠ i + 1 by omega]
          by_cases ha1 : a = i + 1
          · subst ha1
            simp only [↓reduceIte]
            exact hwin i b (Nat.le_refl _) (by omega) (by omega)
              (fun h ↦ hne_pair (Prod.ext rfl (by have := (Prod.ext_iff.mp h).2; omega)))
          · simp only [ha1, ↓reduceIte]
            exact hwin a b (by omega) hab (by omega)
              (fun h ↦ by have := (Prod.ext_iff.mp h).1; omega)
        obtain ⟨α_fin, hlen_fin, hnn_fin, hle_fin⟩ :=
          ih_d α' hnb' hnn' (i + 1) (by omega) hid' hsame' hwin'
        exact ⟨α_fin, hlen' ▸ hlen_fin, hnn_fin, semLe_trans ns hle_α' hle_fin⟩
      · by_cases hswap2 : ns.Incomp τₖ.node σ₂.node
        · obtain ⟨α', hlen', hle_α', hmem', hget'⟩ :=
            swap_incomp_at ns (k := i + d') (by omega) hswap2
          have hnb' : NonBreaking ns α' := nonBreaking_of_semLe ns hnb hle_α'
          have hnn' : ∀ σ ∈ α', ¬ σ.IsNull := fun x hx ↦ hnn x (hmem' x hx)
          have hid' : i + d' < α'.length := by omega
          have hsame' : (α'[i]'(by omega)).node = α'[i + d'].node := by
            rw [hget' i (by omega), hget' (i + d') (by omega)]
            simp only [show ¬ i = i + d' by omega, ↓reduceIte,
              show ¬ i = i + d' + 1 by omega]
            simpa [show i + d' + 1 = i + (d' + 1) by omega] using hsame
          have hwin' : ∀ a b, i ≤ a → ∀ (hab : a < b) (hb : b ≤ i + d'),
              (a, b) ≠ (i, i + d') →
              (α'[a]'(by omega)).node ≠ (α'[b]'(by omega)).node := by
            intro a b ha hab hb hne_pair
            rw [hget' a (by omega), hget' b (by omega)]
            simp only [show a ≠ i + d' by omega, ↓reduceIte, show a ≠ i + d' + 1 by omega,
              show b ≠ i + d' + 1 by omega]
            by_cases hb1 : b = i + d'
            · subst hb1
              simp only [↓reduceIte]
              exact hwin a (i + (d' + 1)) ha (by omega) (Nat.le_refl _)
                (fun h ↦ hne_pair (Prod.ext (by have := (Prod.ext_iff.mp h).1; omega) rfl))
            · simp only [hb1, ↓reduceIte]
              exact hwin a b ha hab (by omega)
                (fun h ↦ by have := (Prod.ext_iff.mp h).2; omega)
          obtain ⟨α_fin, hlen_fin, hnn_fin, hle_fin⟩ :=
            ih_d α' hnb' hnn' i (by omega) hid' hsame' hwin'
          exact ⟨α_fin, hlen' ▸ hlen_fin, hnn_fin, semLe_trans ns hle_α' hle_fin⟩
        · exfalso
          rw [Namespace.incomp_def, not_not] at hswap1 hswap2
          have hne1 : σ₁.node ≠ τ₁.node := hwin i (i + 1) (Nat.le_refl _) (by omega) (by omega)
            (fun h ↦ by have := (Prod.ext_iff.mp h).2; omega)
          have hne2 : τₖ.node ≠ σ₂.node := hwin (i + d') (i + (d' + 1)) (by omega) (by omega)
            (Nat.le_refl _) (fun h ↦ by have := (Prod.ext_iff.mp h).1; omega)
          have hnb1 : NonBreaking ns [σ₁, τ₁] :=
            nonBreaking_sublist_mid ns ((split_pair_at (by omega : i + 1 < α.length)) ▸ hnb)
          have hnb2 : NonBreaking ns [τₖ, σ₂] :=
            nonBreaking_sublist_mid ns ((split_pair_at (k := i + d') (by omega)) ▸ hnb)
          have hexec1 := (prop2_comp ns hσ₁_nn hτ₁_nn hne1 hswap1).mp hnb1
          have hexec2 := (prop2_comp ns hτₖ_nn hσ₂_nn hne2 hswap2).mp hnb2
          obtain ⟨Φ, _, hΦ⟩ := (nonBreaking_iff_exists_some ns α).mp hnb
          let mid := (α.drop (i + 1)).take d'
          have hmid_len : mid.length = d' := by simp [mid]; omega
          have hsplit_all : α = α.take i ++ [σ₁] ++ mid ++ [σ₂] ++ α.drop (i + d' + 2) := by
            have h1 : α.take (i + 1) = α.take i ++ [σ₁] :=
              List.take_succ_eq_append_getElem (by omega)
            have h2 : α.take (i + (d' + 1)) = α.take (i + 1) ++ mid := by
              have h2' := List.take_add (l := α) (i := i + 1) (j := d')
              rw [show i + 1 + d' = i + (d' + 1) by omega] at h2'
              exact h2'
            have h3 : α.take (i + d' + 2) = α.take (i + (d' + 1)) ++ [σ₂] := by
              have h3' :=
                List.take_succ_eq_append_getElem (l := α) (i := i + (d' + 1)) (by omega)
              rw [show i + (d' + 1) + 1 = i + d' + 2 by omega] at h3'
              exact h3'
            calc
              α = α.take (i + d' + 2) ++ α.drop (i + d' + 2) :=
                (List.take_append_drop (i + d' + 2) α).symm
              _ = (α.take (i + (d' + 1)) ++ [σ₂]) ++ α.drop (i + d' + 2) := by rw [h3]
              _ = ((α.take (i + 1) ++ mid) ++ [σ₂]) ++ α.drop (i + d' + 2) := by rw [h2]
              _ = (((α.take i ++ [σ₁]) ++ mid) ++ [σ₂]) ++ α.drop (i + d' + 2) := by rw [h1]
              _ = α.take i ++ [σ₁] ++ mid ++ [σ₂] ++ α.drop (i + d' + 2) := by
                simp only [List.append_assoc]
          have hΦ' := hΦ
          rw [hsplit_all, List.append_assoc, List.append_assoc, List.append_assoc,
            applySeq_append, Option.bind_eq_some_iff] at hΦ'
          obtain ⟨Φᵢ, _, hrest1⟩ := hΦ'
          rw [List.singleton_append, applySeq_cons, Option.bind_eq_some_iff] at hrest1
          obtain ⟨Φᵢ₁, hσ₁_exec, hrest2⟩ := hrest1
          rw [applySeq_append, Option.bind_eq_some_iff] at hrest2
          obtain ⟨Φ_last, hmid_exec, hrest3⟩ := hrest2
          rw [List.singleton_append, applySeq_cons, Option.bind_eq_some_iff] at hrest3
          obtain ⟨_, hσ₂_exec, _⟩ := hrest3
          have hmid_no_n : ∀ c ∈ mid, c.node ≠ σ₁.node := by
            intro c hc heqc
            obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hc
            simp only [mid, List.length_take, List.length_drop] at hidx
            have hget_mid : mid[idx] = α[i + 1 + idx]'(by omega) := by
              simp [mid, List.getElem_take, List.getElem_drop]
            rw [hget_mid] at heqc
            exact hwin i (i + 1 + idx) (Nat.le_refl _) (by omega) (by omega)
              (fun h ↦ by have := (Prod.ext_iff.mp h).2; omega) heqc.symm
          have hval_n : Φ_last.val σ₁.node = σ₁.post := by
            rw [node_val_invariant_of_not_mem ns hmid_no_n hmid_exec,
              applyCmd_val_self ns hσ₁_exec]
          have hσ₂_pre : Φ_last.val σ₂.node = σ₂.pre :=
            Cmd.applicable_pre ns (applyCmd_applicable ns hσ₂_exec)
          rw [← hnode_eq] at hσ₂_pre
          have hpre_eq_post : σ₂.pre = σ₁.post := hσ₂_pre.symm.trans hval_n
          rcases hexec1.same_dir_or_destr with ⟨hσ₁_d, hτ₁_d, hpar1⟩ | ⟨hσ₁_c, _, hpar1⟩ <;>
            rcases hexec2.same_dir_or_destr with ⟨hτₖ_d, hσ₂_d, hpar2⟩ | ⟨hτₖ_c, hσ₂_c, hpar2⟩
          · rw [Cmd.isDestructor_def] at hσ₁_d hσ₂_d
            have hσ₁_emp : σ₁.post = .empty := by
              rw [execOrder_def] at hexec1
              rcases hexec1 with ⟨_, _, h2, _⟩ | ⟨_, h1, h2, _⟩
              · cases h' : σ₁.post <;> simp [h'] at h2 ⊢
              · exfalso
                rcases h1 with h1 | h1 <;> simp [h1, h2] at hσ₁_d
            rw [hσ₁_emp] at hpre_eq_post
            rw [hpre_eq_post, NodeVal.type_empty, NodeType.rank_empty] at hσ₂_d
            omega
          · have hsame_par : τₖ.node = τ₁.node := by
              rw [← hnode_eq] at hpar2
              exact Option.some.inj (hpar2.symm.trans hpar1)
            have hd_eq : d' = 1 := by
              by_contra hd_ne
              exact hwin (i + 1) (i + d') (by omega) (by omega) (by omega)
                (fun h ↦ by have := (Prod.ext_iff.mp h).1; omega) hsame_par.symm
            subst hd_eq
            have h_eq_cmd : τ₁ = τₖ := rfl
            rw [← h_eq_cmd, Cmd.isConstructor_def] at hτₖ_c
            rw [Cmd.isDestructor_def] at hτ₁_d
            omega
          · have hτₖ_pre_ne_empty : τₖ.pre ≠ .empty := by
              intro hemp
              rw [Cmd.isDestructor_def, hemp, NodeVal.type_empty, NodeType.rank_empty] at hτₖ_d
              omega
            have hc_mem_mid : ∃ j, ∃ (hj : j < mid.length - 1),
                (mid[j]'(by omega)).node = τₖ.node := by
              by_contra hno
              have hlast : mid[mid.length - 1]'(by omega) = τₖ := by
                have hm : mid.length - 1 = d' - 1 := by omega
                simp only [mid, hm, List.getElem_take, List.getElem_drop, τₖ]
                congr 1; omega
              have hmid_split : mid = mid.take (mid.length - 1) ++ [τₖ] := by
                calc
                  mid = mid.take mid.length := List.take_length.symm
                  _ = mid.take (mid.length - 1 + 1) := by congr 1; omega
                  _ = mid.take (mid.length - 1) ++ [mid[mid.length - 1]'(by omega)] :=
                    List.take_succ_eq_append_getElem (by omega)
                  _ = mid.take (mid.length - 1) ++ [τₖ] := by rw [hlast]
              have hno_c : ∀ c ∈ mid.take (mid.length - 1), c.node ≠ τₖ.node := by
                intro c hc heqc
                obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
                simp only [List.length_take] at hj
                have hj' : j < mid.length - 1 := by omega
                rw [List.getElem_take] at heqc
                exact hno ⟨j, hj', heqc⟩
              have hmid' := hmid_exec
              rw [hmid_split, applySeq_append, Option.bind_eq_some_iff] at hmid'
              obtain ⟨Φ_preτ, htake, hτₖ_exec⟩ := hmid'
              rw [applySeq_singleton] at hτₖ_exec
              have hpre_τₖ : Φ_preτ.val τₖ.node = τₖ.pre :=
                Cmd.applicable_pre ns (applyCmd_applicable ns hτₖ_exec)
              have hΦi1_c : Φᵢ₁.val τₖ.node = Φ_preτ.val τₖ.node :=
                (node_val_invariant_of_not_mem ns hno_c htake).symm
              have hc_ne_σ₁ : τₖ.node ≠ σ₁.node := by
                intro h; rw [hnode_eq] at h; exact ns.parent_ne_self hpar2 h.symm
              have hΦi_c : Φᵢ.val τₖ.node = Φᵢ₁.val τₖ.node :=
                (applyCmd_val_ne ns hσ₁_exec hc_ne_σ₁).symm
              have hΦi_n_dir : Φᵢ.val σ₁.node = .dir := by
                have hc_ne_empty : Φᵢ.val τₖ.node ≠ .empty := by
                  rw [hΦi_c, hΦi1_c, hpre_τₖ]; exact hτₖ_pre_ne_empty
                rw [← hnode_eq] at hpar2
                exact Φᵢ.tree_prop hpar2 hc_ne_empty
              have hσ₁_pre_dir : σ₁.pre = .dir :=
                (Cmd.applicable_pre ns (applyCmd_applicable ns hσ₁_exec)).symm.trans hΦi_n_dir
              rw [Cmd.isConstructor_def, hσ₁_pre_dir, NodeVal.type_dir, NodeType.rank_dir]
                at hσ₁_c
              have : σ₁.post.type.rank ≤ 2 := by cases σ₁.post.type <;> simp
              omega
            obtain ⟨j, hj_lt, heqj⟩ := hc_mem_mid
            have hj_mid : j < mid.length := by omega
            have hget_mid : mid[j] = α[i + 1 + j]'(by omega) := by
              simp [mid, List.getElem_take, List.getElem_drop]
            rw [hget_mid] at heqj
            exact hwin (i + 1 + j) (i + d') (by omega) (by omega) (by omega)
              (fun h ↦ by have := (Prod.ext_iff.mp h).1; omega) heqj
          · rw [Cmd.isConstructor_def] at hσ₁_c hσ₂_c
            have hσ₁_dir : σ₁.post = .dir := by
              rw [execOrder_def] at hexec1
              rcases hexec1 with ⟨_, _, h2, _⟩ | ⟨_, _, h2, _⟩
              · exfalso
                rw [h2, NodeType.rank_empty] at hσ₁_c
                omega
              · cases h' : σ₁.post <;> simp [h'] at h2 ⊢
            rw [hσ₁_dir] at hpre_eq_post
            rw [hpre_eq_post, NodeVal.type_dir, NodeType.rank_dir] at hσ₂_c
            have : σ₂.post.type.rank ≤ 2 := by cases σ₂.post.type <;> simp
            omega

private theorem prop3_aux : ∀ (n : Nat) (α : List (Cmd N F)),
    α.length ≤ n → NonBreaking ns α → (∀ σ ∈ α, ¬ σ.IsNull) →
    ∃ α_star : List (Cmd N F), IsCanonicalSeq ns α_star ∧ SemLe ns α α_star := by
  intro n
  induction n with
  | zero =>
    intro α hlen hnb _
    have hnil : α = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst hnil
    exact ⟨[], (isCanonicalSeq_def ns []).mpr ⟨fun _ h ↦ (List.not_mem_nil h).elim,
      List.nodup_nil, hnb⟩, semLe_refl ns []⟩
  | succ n ih =>
    intro α hlen hnb hnn
    by_cases hnodup : (α.map Cmd.node).Nodup
    · exact ⟨α, (isCanonicalSeq_def ns α).mpr ⟨hnn, hnodup, hnb⟩, semLe_refl ns α⟩
    · obtain ⟨d, i, hd1, hid, hsame, hmin⟩ := exists_closest_pair hnodup
      have hwin : ∀ a b, i ≤ a → ∀ (hab : a < b) (hb : b ≤ i + d), (a, b) ≠ (i, i + d) →
          (α[a]'(by omega)).node ≠ (α[b]'(by omega)).node := by
        intro a b _ hab hb hne_pair heq
        have hlt : b - a < d := by
          by_contra hge
          have : b - a = d := by omega
          exact hne_pair (by ext <;> omega)
        exact hmin a b hab (Nat.lt_of_le_of_lt hb hid) hlt heq
      obtain ⟨α', hlt', hnn', hle'⟩ := reduce_gap_step ns d α hnb hnn i hd1 hid hsame hwin
      have hnb' : NonBreaking ns α' := nonBreaking_of_semLe ns hnb hle'
      obtain ⟨α_star, hcan, hle_star⟩ := ih α' (by omega) hnb' hnn'
      exact ⟨α_star, hcan, semLe_trans ns hle' hle_star⟩

/-- Proposition 3: Every non-breaking command sequence `α` has a canonical sequence `α*`
semantically extending it (`α ⊑ α*`). -/
theorem prop3_exists_canonical {α : List (Cmd N F)} (hα : NonBreaking ns α) :
    ∃ α_star : List (Cmd N F), IsCanonicalSeq ns α_star ∧ SemLe ns α α_star := by
  obtain ⟨α', _, hnn, hle⟩ := filter_nonNull ns α
  have hnb' : NonBreaking ns α' := nonBreaking_of_semLe ns hα hle
  obtain ⟨α_star, hcan, hle_star⟩ := prop3_aux ns α'.length α' (Nat.le_refl _) hnb' hnn
  exact ⟨α_star, hcan, semLe_trans ns hle hle_star⟩

/-! ### 2. Syntactical Characterization of Canonical Sequences (`thm:canonical`) -/

/-- A sequence `α` honors `≪` if whenever `σ ≪ τ` both occur in `α`, `σ` precedes `τ`. -/
def HonorsExecOrder (α : List (Cmd N F)) : Prop :=
  ∀ ⦃i j : Nat⦄ (hi : i < α.length) (hj : j < α.length),
    ExecOrder ns α[i] α[j] → i < j

theorem honorsExecOrder_def (α : List (Cmd N F)) :
    HonorsExecOrder ns α ↔
      ∀ ⦃i j : Nat⦄ (hi : i < α.length) (hj : j < α.length),
        ExecOrder ns α[i] α[j] → i < j := Iff.rfl

/-- Two commands `σ, τ` are `≪`-chain connected within a set `S` if there is a directed `≪`-path
inside `S` from `σ` to `τ` or from `τ` to `σ`. -/
def ChainConnected (S : Set (Cmd N F)) (σ τ : Cmd N F) : Prop :=
  Relation.ReflTransGen (fun a b ↦ a ∈ S ∧ b ∈ S ∧ ExecOrder ns a b) σ τ ∨
  Relation.ReflTransGen (fun a b ↦ a ∈ S ∧ b ∈ S ∧ ExecOrder ns a b) τ σ

theorem chainConnected_def (S : Set (Cmd N F)) (σ τ : Cmd N F) :
    ChainConnected ns S σ τ ↔
      Relation.ReflTransGen (fun a b ↦ a ∈ S ∧ b ∈ S ∧ ExecOrder ns a b) σ τ ∨
      Relation.ReflTransGen (fun a b ↦ a ∈ S ∧ b ∈ S ∧ ExecOrder ns a b) τ σ := Iff.rfl

theorem ChainConnected.symm {S : Set (Cmd N F)} {σ τ : Cmd N F}
    (h : ChainConnected ns S σ τ) : ChainConnected ns S τ σ := by
  rw [chainConnected_def] at h ⊢; exact h.symm

theorem ChainConnected.refl (S : Set (Cmd N F)) (σ : Cmd N F) :
    ChainConnected ns S σ σ := by
  rw [chainConnected_def]; exact Or.inl Relation.ReflTransGen.refl

/-- A command set `S` is `≪`-connected if any two commands in `S` on comparable nodes are connected
by an `≪`-chain whose elements lie in `S`. -/
def ExecConnected (S : Set (Cmd N F)) : Prop :=
  ∀ ⦃σ τ : Cmd N F⦄, σ ∈ S → τ ∈ S → ns.Comparable σ.node τ.node → ChainConnected ns S σ τ

theorem execConnected_def (S : Set (Cmd N F)) :
    ExecConnected ns S ↔
      ∀ ⦃σ τ : Cmd N F⦄, σ ∈ S → τ ∈ S → ns.Comparable σ.node τ.node →
        ChainConnected ns S σ τ := Iff.rfl

/-- Syntactical `≪`-connectivity for a command sequence `α`. -/
def ExecConnectedSeq (α : List (Cmd N F)) : Prop :=
  ExecConnected ns {σ : Cmd N F | σ ∈ α}

theorem execConnectedSeq_def (α : List (Cmd N F)) :
    ExecConnectedSeq ns α ↔ ExecConnected ns {σ : Cmd N F | σ ∈ α} := Iff.rfl

private theorem honorsExecOrder_of_canonical {α : List (Cmd N F)}
    (hnodup : (α.map Cmd.node).Nodup) (hnb : NonBreaking ns α) : HonorsExecOrder ns α := by
  rw [honorsExecOrder_def]
  intro i j hi hj hexec
  by_contra hij
  have hji : j < i := by
    rcases Nat.lt_trichotomy i j with hlt | heq | hgt
    · exact (hij hlt).elim
    · have heqc : α[i] = α[j] := by simp [heq]
      rw [heqc] at hexec
      exact ((ExecOrder.irrefl ns α[j]) hexec).elim
    · exact hgt
  obtain ⟨Φ, _, hΦ⟩ := (nonBreaking_iff_exists_some ns α).mp hnb
  have hpre_take : α.take j ++ [α[j]] ++ (α.drop (j + 1)).take (i - j - 1) = α.take i := by
    have h1 : α.take (j + 1) = α.take j ++ [α[j]] :=
      List.take_succ_eq_append_getElem hj
    have h2 : α.take (j + 1 + (i - j - 1)) =
        α.take (j + 1) ++ (α.drop (j + 1)).take (i - j - 1) :=
      List.take_add (l := α) (i := j + 1) (j := i - j - 1)
    rw [show j + 1 + (i - j - 1) = i by omega, h1] at h2
    exact h2.symm
  have hsplit : α = α.take j ++ [α[j]] ++ (α.drop (j + 1)).take (i - j - 1) ++ [α[i]] ++
      α.drop (i + 1) := by
    have h3 : α.take (i + 1) = α.take i ++ [α[i]] :=
      List.take_succ_eq_append_getElem hi
    calc
      α = α.take (i + 1) ++ α.drop (i + 1) := (List.take_append_drop (i + 1) α).symm
      _ = (α.take i ++ [α[i]]) ++ α.drop (i + 1) := by rw [h3]
      _ = ((α.take j ++ [α[j]] ++ (α.drop (j + 1)).take (i - j - 1)) ++ [α[i]]) ++
          α.drop (i + 1) := by rw [hpre_take]
  have hnodup_all : ∀ k₁ k₂ (hk₁ : k₁ < α.length) (hk₂ : k₂ < α.length),
      k₁ ≠ k₂ → α[k₁].node ≠ α[k₂].node := by
    intro k₁ k₂ hk₁ hk₂ hne
    rcases Nat.lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact (nodup_map_iff_forall_idx.mp hnodup) k₁ k₂ hk₁ hk₂ hlt
    · exact (hne rfl).elim
    · exact Ne.symm ((nodup_map_iff_forall_idx.mp hnodup) k₂ k₁ hk₂ hk₁ hgt)
  have hno_σ_pre : ∀ c ∈ α.take j ++ [α[j]] ++ (α.drop (j + 1)).take (i - j - 1),
      c.node ≠ α[i].node := by
    intro c hc heqc
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
    have hki : k < i := by
      have hlen_i : (α.take j ++ [α[j]] ++ (α.drop (j + 1)).take (i - j - 1)).length = i := by
        rw [hpre_take]; exact List.length_take_of_le (Nat.le_of_lt hi)
      omega
    have hget_k : (α.take j ++ [α[j]] ++ (α.drop (j + 1)).take (i - j - 1))[k] = α[k] := by
      simp only [hpre_take, List.getElem_take]
    rw [hget_k] at heqc
    exact hnodup_all k i (Nat.lt_trans hki hi) hi (Nat.ne_of_lt hki) heqc
  have hassoc : (α.take j ++ [α[j]] ++ (α.drop (j + 1)).take (i - j - 1) ++ [α[i]] ++
      α.drop (i + 1)) =
      (α.take j ++ [α[j]]) ++ ((α.drop (j + 1)).take (i - j - 1) ++ [α[i]] ++
      α.drop (i + 1)) := by
    simp only [List.append_assoc]
  rw [hsplit, hassoc, applySeq_append, Option.bind_eq_some_iff] at hΦ
  obtain ⟨Φ_τ, hprefix_τ, hrest⟩ := hΦ
  have hΦ_τ_of_j : Φ_τ.val α[j].node = α[j].post := by
    rw [applySeq_append, Option.bind_eq_some_iff] at hprefix_τ
    obtain ⟨_, _, hτ⟩ := hprefix_τ
    rw [applySeq_singleton] at hτ
    exact applyCmd_val_self ns hτ
  have hΦ_τ_of_i : Φ_τ.val α[i].node = α[i].pre := by
    have h_mid : (α.drop (j + 1)).take (i - j - 1) ++ [α[i]] ++ α.drop (i + 1) =
        ((α.drop (j + 1)).take (i - j - 1)) ++ ([α[i]] ++ α.drop (i + 1)) := by
      simp only [List.append_assoc]
    rw [h_mid, applySeq_append, Option.bind_eq_some_iff] at hrest
    obtain ⟨Φ_preσ, hmid_run, hσ_run⟩ := hrest
    rw [List.singleton_append, applySeq_cons, Option.bind_eq_some_iff] at hσ_run
    obtain ⟨_, hσ_cmd, _⟩ := hσ_run
    have hpre_σ : Φ_preσ.val α[i].node = α[i].pre :=
      Cmd.applicable_pre ns (applyCmd_applicable ns hσ_cmd)
    have hno_mid : ∀ c ∈ (α.drop (j + 1)).take (i - j - 1), c.node ≠ α[i].node :=
      fun c hc ↦ hno_σ_pre c (by simp [hc])
    rwa [node_val_invariant_of_not_mem ns hno_mid hmid_run] at hpre_σ
  rw [execOrder_def] at hexec
  rcases hexec with ⟨hpc, hσpre, _, _, hτpost⟩ | ⟨hpc, hσpre, _, _, hτpost⟩
  · have hσ_ne_empty : α[i].pre ≠ .empty := by
      intro h0
      rcases hσpre with h | h <;> simp [h0] at h
    have hτ_ne_dir : α[j].post ≠ .dir := by
      intro h0
      rcases hτpost with h | h <;> simp [h0] at h
    have hdir := Φ_τ.tree_prop hpc (by rw [hΦ_τ_of_i]; exact hσ_ne_empty)
    rw [hΦ_τ_of_j] at hdir
    exact hτ_ne_dir hdir
  · have hτ_ne_empty : α[j].post ≠ .empty := by
      intro h0
      rcases hτpost with h | h <;> simp [h0] at h
    have hσ_ne_dir : α[i].pre ≠ .dir := by
      intro h0
      rcases hσpre with h | h <;> simp [h0] at h
    have hdir := Φ_τ.tree_prop hpc (by rw [hΦ_τ_of_j]; exact hτ_ne_empty)
    rw [hΦ_τ_of_i] at hdir
    exact hσ_ne_dir hdir

private theorem execConnected_down_chain {α : List (Cmd N F)} {Φ Ψ : Filesystem ns F}
    (hdiff_iff : ∀ k, Φ.val k ≠ Ψ.val k ↔ ∃ σ ∈ α, σ.node = k)
    (hvals : ∀ σ ∈ α, Φ.val σ.node = σ.pre ∧ Ψ.val σ.node = σ.post)
    {b : N} {τ : Cmd N F} (hτ : τ ∈ α) (hτb : τ.node = b) (hΨb : Ψ.val b ≠ .empty) :
    ∀ {x : N}, ns.IsAnc x b → Φ.val x ≠ .dir → Ψ.val x = .dir →
      ∀ {ω : Cmd N F}, ω ∈ α → ω.node = x →
      Relation.ReflTransGen (fun u v ↦ u ∈ α ∧ v ∈ α ∧ ExecOrder ns u v) ω τ := by
  intro x hxb
  rw [Namespace.isAnc_def] at hxb
  induction hxb using Relation.TransGen.head_induction_on with
  | @single x hxb =>
    intro hΦx hΨx ω hω hωx
    rw [Namespace.step_def] at hxb
    have hΦb : Φ.val b = .empty := Φ.val_eq_empty_of_isAnc_of_ne_dir (ns.isAnc_of_parent hxb) hΦx
    obtain ⟨hωpre, hωpost⟩ := hvals ω hω
    obtain ⟨hτpre, hτpost⟩ := hvals τ hτ
    rw [hωx] at hωpre hωpost
    rw [hτb] at hτpre hτpost
    refine Relation.ReflTransGen.single ⟨hω, hτ, (execOrder_def ns ω τ).mpr (Or.inr
      ⟨?_, ?_, ?_, ?_, ?_⟩)⟩
    · rw [hωx, hτb]; exact hxb
    · cases h' : ω.pre with
      | empty => simp
      | file _ => simp
      | dir => exact (hΦx (hωpre.trans h')).elim
    · simp [← hωpost, hΨx]
    · simp [← hτpre, hΦb]
    · cases h' : τ.post with
      | empty => exact (hΨb (hτpost.trans h')).elim
      | file _ => simp
      | dir => simp
  | @head x z hxz hzb ih =>
    intro hΦx hΨx ω hω hωx
    rw [Namespace.step_def] at hxz
    have hΦz : Φ.val z = .empty := Φ.val_eq_empty_of_isAnc_of_ne_dir (ns.isAnc_of_parent hxz) hΦx
    have hΨz : Ψ.val z = .dir := Ψ.val_eq_dir_of_isAnc ((ns.isAnc_def _ _).mpr hzb) hΨb
    have hz_diff : Φ.val z ≠ Ψ.val z := by rw [hΦz, hΨz]; exact (by cases ·)
    obtain ⟨ωz, hωz, hωzn⟩ := (hdiff_iff z).mp hz_diff
    obtain ⟨hωpre, hωpost⟩ := hvals ω hω
    obtain ⟨hωzpre, hωzpost⟩ := hvals ωz hωz
    rw [hωx] at hωpre hωpost
    rw [hωzn] at hωzpre hωzpost
    have hexec : ExecOrder ns ω ωz := by
      rw [execOrder_def]
      refine Or.inr ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hωx, hωzn]; exact hxz
      · cases h' : ω.pre with
        | empty => simp
        | file _ => simp
        | dir => exact (hΦx (hωpre.trans h')).elim
      · simp [← hωpost, hΨx]
      · simp [← hωzpre, hΦz]
      · simp [← hωzpost, hΨz]
    exact Relation.ReflTransGen.head ⟨hω, hωz, hexec⟩
      (ih (by rw [hΦz]; exact (by cases ·)) hΨz hωz hωzn)

private theorem execConnected_up_chain {α : List (Cmd N F)} {Φ Ψ : Filesystem ns F}
    (hdiff_iff : ∀ k, Φ.val k ≠ Ψ.val k ↔ ∃ σ ∈ α, σ.node = k)
    (hvals : ∀ σ ∈ α, Φ.val σ.node = σ.pre ∧ Ψ.val σ.node = σ.post)
    {a : N} {σ : Cmd N F} (hσ : σ ∈ α) (hσa : σ.node = a)
    (hΦa : Φ.val a = .dir) (hΨa : Ψ.val a ≠ .dir) :
    ∀ {y : N}, ns.IsAnc a y → Φ.val y ≠ .empty → Ψ.val y = .empty →
      ∀ {ω : Cmd N F}, ω ∈ α → ω.node = y →
      Relation.ReflTransGen (fun u v ↦ u ∈ α ∧ v ∈ α ∧ ExecOrder ns u v) ω σ := by
  intro y hay
  rw [Namespace.isAnc_def] at hay
  induction hay with
  | @single y hya =>
    intro hΦy hΨy ω hω hωy
    rw [Namespace.step_def] at hya
    obtain ⟨hωpre, hωpost⟩ := hvals ω hω
    obtain ⟨hσpre, hσpost⟩ := hvals σ hσ
    rw [hωy] at hωpre hωpost
    rw [hσa] at hσpre hσpost
    refine Relation.ReflTransGen.single ⟨hω, hσ, (execOrder_def ns ω σ).mpr (Or.inl
      ⟨?_, ?_, ?_, ?_, ?_⟩)⟩
    · rw [hωy, hσa]; exact hya
    · cases h' : ω.pre with
      | empty => exact (hΦy (hωpre.trans h')).elim
      | file _ => simp
      | dir => simp
    · simp [← hωpost, hΨy]
    · simp [← hσpre, hΦa]
    · cases h' : σ.post with
      | empty => simp
      | file _ => simp
      | dir => exact (hΨa (hσpost.trans h')).elim
  | @tail z y haz hzy ih =>
    intro hΦy hΨy ω hω hωy
    rw [Namespace.step_def] at hzy
    have hΦz : Φ.val z = .dir := Φ.tree_prop hzy hΦy
    have hΨz : Ψ.val z = .empty :=
      Ψ.val_eq_empty_of_isAnc_of_ne_dir ((ns.isAnc_def _ _).mpr haz) hΨa
    have hz_diff : Φ.val z ≠ Ψ.val z := by rw [hΦz, hΨz]; exact (by cases ·)
    obtain ⟨ωz, hωz, hωzn⟩ := (hdiff_iff z).mp hz_diff
    obtain ⟨hωpre, hωpost⟩ := hvals ω hω
    obtain ⟨hωzpre, hωzpost⟩ := hvals ωz hωz
    rw [hωy] at hωpre hωpost
    rw [hωzn] at hωzpre hωzpost
    have hexec : ExecOrder ns ω ωz := by
      rw [execOrder_def]
      refine Or.inl ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hωy, hωzn]; exact hzy
      · cases h' : ω.pre with
        | empty => exact (hΦy (hωpre.trans h')).elim
        | file _ => simp
        | dir => simp
      · simp [← hωpost, hΨy]
      · simp [← hωzpre, hΦz]
      · simp [← hωzpost, hΨz]
    exact Relation.ReflTransGen.head ⟨hω, hωz, hexec⟩
      (ih (by rw [hΦz]; exact (by cases ·)) hΨz hωz hωzn)

private theorem execConnected_of_canonical {α : List (Cmd N F)}
    (hnn : ∀ σ ∈ α, ¬ σ.IsNull) (hnodup : (α.map Cmd.node).Nodup)
    (hnb : NonBreaking ns α) : ExecConnectedSeq ns α := by
  obtain ⟨Φ, Ψ, hΦ⟩ := (nonBreaking_iff_exists_some ns α).mp hnb
  obtain ⟨hvals, huntouched⟩ := applySeq_nodup_node_val ns hnodup hΦ
  have hdiff_iff : ∀ k, Φ.val k ≠ Ψ.val k ↔ ∃ σ ∈ α, σ.node = k := by
    intro k
    constructor
    · intro hne
      by_contra hno
      exact hne (huntouched k (fun σ hσ heq ↦ hno ⟨σ, hσ, heq⟩)).symm
    · rintro ⟨σ, hσ, rfl⟩
      obtain ⟨hpre, hpost⟩ := hvals σ hσ
      rw [hpre, hpost]
      exact mt (Cmd.isNull_def σ).mpr (hnn σ hσ)
  have hanc : ∀ {σ τ : Cmd N F}, σ ∈ α → τ ∈ α → ns.IsAnc σ.node τ.node →
      ChainConnected ns {c | c ∈ α} σ τ := by
    intro σ τ hσ hτ hab
    have hdiff_a : Φ.val σ.node ≠ Ψ.val σ.node := (hdiff_iff σ.node).mpr ⟨σ, hσ, rfl⟩
    have hdiff_b : Φ.val τ.node ≠ Ψ.val τ.node := (hdiff_iff τ.node).mpr ⟨τ, hτ, rfl⟩
    by_cases hΦb : Φ.val τ.node = .empty
    · have hΨb : Ψ.val τ.node ≠ .empty := fun h ↦ hdiff_b (hΦb.trans h.symm)
      have hΨa : Ψ.val σ.node = .dir := Ψ.val_eq_dir_of_isAnc hab hΨb
      have hΦa : Φ.val σ.node ≠ .dir := fun h ↦ hdiff_a (h.trans hΨa.symm)
      rw [chainConnected_def]
      exact Or.inl (execConnected_down_chain ns hdiff_iff hvals hτ rfl hΨb hab hΦa hΨa hσ rfl)
    · have hΨb : Ψ.val τ.node = .empty := by
        by_contra hΨb_ne
        have h1 := Φ.val_eq_dir_of_isAnc hab hΦb
        have h2 := Ψ.val_eq_dir_of_isAnc hab hΨb_ne
        exact hdiff_a (h1.trans h2.symm)
      have hΦa : Φ.val σ.node = .dir := Φ.val_eq_dir_of_isAnc hab hΦb
      have hΨa : Ψ.val σ.node ≠ .dir := fun h ↦ hdiff_a (hΦa.trans h.symm)
      rw [chainConnected_def]
      exact Or.inr (execConnected_up_chain ns hdiff_iff hvals hσ rfl hΦa hΨa hab hΦb hΨb hτ rfl)
  rw [execConnectedSeq_def, execConnected_def]
  intro σ τ hσ hτ hcomp
  rw [Namespace.comparable_def] at hcomp
  by_cases hnode : σ.node = τ.node
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hσ
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ
    rcases Nat.lt_trichotomy i j with hij | rfl | hji
    · exact ((nodup_map_iff_forall_idx.mp hnodup) i j hi hj hij hnode).elim
    · exact ChainConnected.refl ns _ _
    · exact ((nodup_map_iff_forall_idx.mp hnodup) j i hj hi hji hnode.symm).elim
  · rcases hcomp with h | h
    · exact hanc hσ hτ ((ns.isAnc_iff_isAncEq_and_ne).mpr ⟨h, hnode⟩)
    · exact (hanc hτ hσ ((ns.isAnc_iff_isAncEq_and_ne).mpr ⟨h, Ne.symm hnode⟩)).symm

private theorem reflTransGen_crosses_anc_up {S : Set (Cmd N F)} {c : N} {u v : Cmd N F}
    (h : Relation.ReflTransGen (fun a b ↦ a ∈ S ∧ b ∈ S ∧ ExecOrder ns a b) u v)
    (hu : ¬ ns.IsAncEq c u.node) (hv : ns.IsAncEq c v.node) :
    ∃ ω ∈ S, ω.node = c := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact (hu hv).elim
  | @head u x hstep hrest ih =>
    by_cases hx : ns.IsAncEq c x.node
    · rcases hstep with ⟨_, hxS, hexec⟩
      rw [execOrder_def] at hexec
      rcases hexec with ⟨hpc, _⟩ | ⟨hpc, _⟩
      · exact (hu (ns.isAncEq_trans hx (ns.isAncEq_of_parent hpc))).elim
      · have hx' := hx
        rw [Namespace.isAncEq_def] at hx'
        rcases Relation.reflTransGen_iff_eq_or_transGen.mp hx' with rfl | hanc
        · exact ⟨x, hxS, rfl⟩
        · obtain ⟨q, hcq, hqx⟩ := ns.isAnc_iff_exists_parent_bot.mp ((ns.isAnc_def _ _).mpr hanc)
          have hqu : q = u.node := Option.some.inj (hqx.symm.trans hpc)
          exact (hu (hqu ▸ hcq)).elim
    · exact ih hx

private theorem reflTransGen_crosses_anc_down {S : Set (Cmd N F)} {c : N} {u v : Cmd N F}
    (h : Relation.ReflTransGen (fun a b ↦ a ∈ S ∧ b ∈ S ∧ ExecOrder ns a b) u v)
    (hu : ns.IsAncEq c u.node) (hv : ¬ ns.IsAncEq c v.node) :
    ∃ ω ∈ S, ω.node = c := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact (hv hu).elim
  | @head u x hstep hrest ih =>
    by_cases hx : ns.IsAncEq c x.node
    · exact ih hx
    · rcases hstep with ⟨huS, _, hexec⟩
      rw [execOrder_def] at hexec
      rcases hexec with ⟨hpc, _⟩ | ⟨hpc, _⟩
      · have hu' := hu
        rw [Namespace.isAncEq_def] at hu'
        rcases Relation.reflTransGen_iff_eq_or_transGen.mp hu' with rfl | hanc
        · exact ⟨u, huS, rfl⟩
        · obtain ⟨q, hcq, hqu⟩ := ns.isAnc_iff_exists_parent_bot.mp ((ns.isAnc_def _ _).mpr hanc)
          have hqx : q = x.node := Option.some.inj (hqu.symm.trans hpc)
          exact (hx (hqx ▸ hcq)).elim
      · exact (hx (ns.isAncEq_trans hu (ns.isAncEq_of_parent hpc))).elim

/-- Any `≪`-chain connection between `σ` and `τ` in `S` visits every intermediate node `c`
satisfying `σ.node ≺ c ≺ τ.node`. -/
theorem chainConnected_between {S : Set (Cmd N F)} {σ τ : Cmd N F}
    (hconn : ChainConnected ns S σ τ) {c : N}
    (hσc : ns.IsAnc σ.node c) (hcτ : ns.IsAnc c τ.node) :
    ∃ ω ∈ S, ω.node = c := by
  have hnot : ¬ ns.IsAncEq c σ.node := fun h ↦
    ns.isAnc_irrefl c (ns.isAnc_of_isAncEq_of_isAnc h hσc)
  have hle : ns.IsAncEq c τ.node := ns.isAncEq_of_isAnc hcτ
  rw [chainConnected_def] at hconn
  rcases hconn with h | h
  · exact reflTransGen_crosses_anc_up ns h hnot hle
  · exact reflTransGen_crosses_anc_down ns h hle hnot

private theorem execOrder_chain_destr_anc {S : Set (Cmd N F)} {u v : Cmd N F}
    (h : Relation.ReflTransGen (fun a b ↦ a ∈ S ∧ b ∈ S ∧ ExecOrder ns a b) u v)
    (hu : u.IsDestructor) : ns.IsAncEq v.node u.node := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ns.isAncEq_refl v.node
  | @head u x hstep hrest ih =>
    rcases ExecOrder.same_dir_or_destr ns hstep.2.2 with ⟨_, hx, hpar⟩ | ⟨hcon, _⟩
    · exact ns.isAncEq_trans (ih hx) (ns.isAncEq_of_parent hpar)
    · rw [Cmd.isDestructor_def] at hu; rw [Cmd.isConstructor_def] at hcon; omega

private theorem execOrder_chain_constr_anc {S : Set (Cmd N F)} {u v : Cmd N F}
    (h : Relation.ReflTransGen (fun a b ↦ a ∈ S ∧ b ∈ S ∧ ExecOrder ns a b) u v)
    (hu : u.IsConstructor) : ns.IsAncEq u.node v.node := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ns.isAncEq_refl v.node
  | @head u x hstep hrest ih =>
    rcases ExecOrder.same_dir_or_destr ns hstep.2.2 with ⟨hdes, _⟩ | ⟨_, hx, hpar⟩
    · rw [Cmd.isConstructor_def] at hu; rw [Cmd.isDestructor_def] at hdes; omega
    · exact ns.isAncEq_trans (ns.isAncEq_of_parent hpar) (ih hx)

private theorem chainConnected_parent_adjacent {S : Set (Cmd N F)} {σ τ : Cmd N F}
    (hconn : ChainConnected ns S σ τ) (hpc : ns.parent τ.node = some σ.node) :
    ExecOrder ns σ τ ∨ ExecOrder ns τ σ := by
  rw [chainConnected_def] at hconn
  rcases hconn with h | h
  · cases h using Relation.ReflTransGen.head_induction_on with
    | refl => exact (ns.parent_ne_self hpc rfl).elim
    | @head _ x hstep hrest =>
      rcases ExecOrder.same_dir_or_destr ns hstep.2.2 with ⟨_, hx, hpar⟩ | ⟨_, hx, hpar⟩
      · have hv := execOrder_chain_destr_anc ns hrest hx
        exfalso
        exact ns.isAnc_irrefl σ.node (ns.isAnc_of_isAnc_of_isAncEq
          (ns.isAnc_trans (ns.isAnc_of_parent hpc)
            (ns.isAnc_of_isAncEq_of_isAnc hv (ns.isAnc_of_parent hpar)))
          (ns.isAncEq_refl σ.node))
      · have hv := execOrder_chain_constr_anc ns hrest hx
        rw [Namespace.isAncEq_def] at hv
        rcases Relation.reflTransGen_iff_eq_or_transGen.mp hv with hxeq | hlt
        · have hx_node : x.node = τ.node := hxeq.symm
          cases hrest using Relation.ReflTransGen.head_induction_on with
          | refl => exact Or.inl hstep.2.2
          | @head _ y hstep2 hrest2 =>
            rcases ExecOrder.same_dir_or_destr ns hstep2.2.2 with ⟨hdes, _⟩ | ⟨_, hy, hpar2⟩
            · rw [Cmd.isConstructor_def] at hx; rw [Cmd.isDestructor_def] at hdes; omega
            · have hy_anc := execOrder_chain_constr_anc ns hrest2 hy
              have hcy := ns.isAnc_of_isAnc_of_isAncEq (ns.isAnc_of_parent hpar2) hy_anc
              exact (ns.isAnc_irrefl x.node (hx_node ▸ hcy)).elim
        · obtain ⟨q, hxq, hqτ⟩ := ns.isAnc_iff_exists_parent_bot.mp ((ns.isAnc_def _ _).mpr hlt)
          have hqσ : q = σ.node := Option.some.inj (hqτ.symm.trans hpc)
          exact (ns.isAnc_irrefl σ.node
            (ns.isAnc_of_isAnc_of_isAncEq (ns.isAnc_of_parent hpar) (hqσ ▸ hxq))).elim
  · cases h using Relation.ReflTransGen.head_induction_on with
    | refl => exact (ns.parent_ne_self hpc rfl).elim
    | @head _ x hstep hrest =>
      rcases ExecOrder.same_dir_or_destr ns hstep.2.2 with ⟨_, hx, hpar⟩ | ⟨_, hx, hpar⟩
      · have hxσ : x.node = σ.node := Option.some.inj (hpar.symm.trans hpc)
        cases hrest using Relation.ReflTransGen.head_induction_on with
        | refl => exact Or.inr hstep.2.2
        | @head _ y hstep2 hrest2 =>
          rcases ExecOrder.same_dir_or_destr ns hstep2.2.2 with ⟨_, hy, hpar2⟩ | ⟨hcon, _⟩
          · have hy_anc := execOrder_chain_destr_anc ns hrest2 hy
            have hcy := ns.isAnc_of_isAncEq_of_isAnc hy_anc (ns.isAnc_of_parent hpar2)
            exact (ns.isAnc_irrefl x.node (hxσ ▸ hcy)).elim
          · rw [Cmd.isDestructor_def] at hx; rw [Cmd.isConstructor_def] at hcon; omega
      · have hv := execOrder_chain_constr_anc ns hrest hx
        exact (ns.isAnc_irrefl σ.node (ns.isAnc_of_isAnc_of_isAncEq (ns.isAnc_of_parent hpc)
          (ns.isAncEq_trans (ns.isAncEq_of_parent hpar) hv))).elim

private theorem list_find_nodup_gen {N F : Type*} (eqb : N → N → Bool)
    (heqb : ∀ a b, eqb a b = true ↔ a = b) :
    ∀ (α : List (Cmd N F)), (α.map Cmd.node).Nodup → ∀ {σ : Cmd N F}, σ ∈ α →
      α.find? (fun c ↦ eqb c.node σ.node) = some σ := by
  intro α hnodup σ hσ
  induction α with
  | nil => cases hσ
  | cons ω rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnodup
    rw [List.find?_cons]
    by_cases heq : ω.node = σ.node
    · have htrue : eqb ω.node σ.node = true := (heqb _ _).mpr heq
      simp only [htrue]
      rcases List.mem_cons.mp hσ with rfl | hσ_rest
      · rfl
      · exact (hnodup.1 σ hσ_rest heq.symm).elim
    · have hfalse : eqb ω.node σ.node = false := by
        cases h : eqb ω.node σ.node
        · rfl
        · exact (heq ((heqb _ _).mp h)).elim
      simp only [hfalse]
      rcases List.mem_cons.mp hσ with rfl | hσ_rest
      · exact (heq rfl).elim
      · exact ih hnodup.2 hσ_rest

private theorem canonical_of_syntax {α : List (Cmd N F)}
    (hnodup : (α.map Cmd.node).Nodup)
    (hhon : HonorsExecOrder ns α) (hconn : ExecConnectedSeq ns α) : NonBreaking ns α := by
  classical
  rw [honorsExecOrder_def] at hhon
  rw [execConnectedSeq_def, execConnected_def] at hconn
  let eqb : N → N → Bool := fun a b ↦ decide (a = b)
  have heqb : ∀ a b : N, eqb a b = true ↔ a = b := fun a b ↦ decide_eq_true_iff
  let val0 : N → NodeVal F := fun k ↦
    match α.find? (fun σ ↦ eqb σ.node k) with
    | some σ => σ.pre
    | none => if ∃ τ ∈ α, ns.IsAnc k τ.node then .dir else .empty
  have hfind_some : ∀ σ ∈ α, α.find? (fun c ↦ eqb c.node σ.node) = some σ :=
    fun σ hσ ↦ list_find_nodup_gen eqb heqb α hnodup hσ
  have hfind_none : ∀ {k : N}, (∀ σ ∈ α, σ.node ≠ k) →
      α.find? (fun σ ↦ eqb σ.node k) = none := by
    intro k hk
    rw [List.find?_eq_none]
    intro σ hσ
    simp [eqb, hk σ hσ]
  have hval0_mem : ∀ σ ∈ α, val0 σ.node = σ.pre := by
    intro σ hσ; simp [val0, hfind_some σ hσ]
  have htree0 : ∀ ⦃p c : N⦄, ns.parent c = some p → val0 c ≠ .empty → val0 p = .dir := by
    intro p c hpc hc
    by_cases hcmem : ∃ τ ∈ α, τ.node = c
    · obtain ⟨τ, hτ, rfl⟩ := hcmem
      have hτpre : τ.pre ≠ .empty := by rwa [hval0_mem τ hτ] at hc
      by_cases hpmem : ∃ σ ∈ α, σ.node = p
      · obtain ⟨σ, hσ, rfl⟩ := hpmem
        have hcomp : ns.Comparable σ.node τ.node :=
          (ns.comparable_def _ _).mpr (Or.inl (ns.isAncEq_of_parent hpc))
        rcases chainConnected_parent_adjacent ns (hconn hσ hτ hcomp) hpc with hex | hex
        · rw [execOrder_def] at hex
          rcases hex with ⟨hpc', _⟩ | ⟨_, _, _, hpreτ, _⟩
          · exact (ns.isAnc_irrefl σ.node (ns.isAnc_trans (ns.isAnc_of_parent hpc)
              (ns.isAnc_of_parent hpc'))).elim
          · exact (hτpre (by cases h' : τ.pre <;> simp [h'] at hpreτ ⊢)).elim
        · rw [execOrder_def] at hex
          rcases hex with ⟨_, _, _, hpreσ, _⟩ | ⟨hpc', _⟩
          · rw [hval0_mem σ hσ]
            cases h' : σ.pre with
            | empty => simp [h'] at hpreσ
            | file _ => simp [h'] at hpreσ
            | dir => rfl
          · exact (ns.isAnc_irrefl σ.node (ns.isAnc_trans (ns.isAnc_of_parent hpc)
              (ns.isAnc_of_parent hpc'))).elim
      · have hnot : ∀ σ ∈ α, σ.node ≠ p := fun σ hσ hp ↦ hpmem ⟨σ, hσ, hp⟩
        simp only [val0, hfind_none hnot]
        exact ite_eq_left_iff.mpr fun hno ↦ (hno ⟨τ, hτ, ns.isAnc_of_parent hpc⟩).elim
    · have hcnot : ∀ σ ∈ α, σ.node ≠ c := fun σ hσ hc' ↦ hcmem ⟨σ, hσ, hc'⟩
      have hcwit : ∃ τ ∈ α, ns.IsAnc c τ.node := by
        by_contra hno
        apply hc
        simp [val0, hfind_none hcnot, hno]
      obtain ⟨τ, hτ, hcτ⟩ := hcwit
      by_cases hpmem : ∃ σ ∈ α, σ.node = p
      · obtain ⟨σ, hσ, rfl⟩ := hpmem
        have hpτ := ns.isAnc_trans (ns.isAnc_of_parent hpc) hcτ
        have hcomp : ns.Comparable σ.node τ.node :=
          (ns.comparable_def _ _).mpr (Or.inl (ns.isAncEq_of_isAnc hpτ))
        obtain ⟨ω, hω, hωc⟩ := chainConnected_between ns
          (hconn hσ hτ hcomp) (ns.isAnc_of_parent hpc) hcτ
        exact (hcnot ω hω hωc).elim
      · have hpnot : ∀ σ ∈ α, σ.node ≠ p := fun σ hσ hp ↦ hpmem ⟨σ, hσ, hp⟩
        simp only [val0, hfind_none hpnot]
        exact ite_eq_left_iff.mpr fun hno ↦
          (hno ⟨τ, hτ, ns.isAnc_trans (ns.isAnc_of_parent hpc) hcτ⟩).elim
  have hsupp0 : {k : N | val0 k ≠ .empty}.Finite := by
    have hfin : (⋃ τ ∈ α, {k : N | ns.IsAncEq k τ.node}).Finite :=
      α.finite_toSet.biUnion (fun τ _ ↦ ns.finite_ancestors τ.node)
    have hsub : {k : N | val0 k ≠ .empty} ⊆ ⋃ τ ∈ α, {k : N | ns.IsAncEq k τ.node} := by
      intro k hk
      by_cases hkmem : ∃ τ ∈ α, τ.node = k
      · obtain ⟨τ, hτ, rfl⟩ := hkmem
        exact Set.mem_iUnion₂.mpr ⟨τ, hτ, ns.isAncEq_refl τ.node⟩
      · have hknot : ∀ σ ∈ α, σ.node ≠ k := fun σ hσ heq ↦ hkmem ⟨σ, hσ, heq⟩
        have hkwit : ∃ τ ∈ α, ns.IsAnc k τ.node := by
          by_contra hno
          exact hk (by simp [val0, hfind_none hknot, hno])
        obtain ⟨τ, hτ, hkτ⟩ := hkwit
        exact Set.mem_iUnion₂.mpr ⟨τ, hτ, ns.isAncEq_of_isAnc hkτ⟩
    exact hfin.subset hsub
  let Φ0 : Filesystem ns F := ⟨val0, htree0, hsupp0⟩
  have hrun : ∀ (i : Nat) (hi : i ≤ α.length),
      ∃ Φ : Filesystem ns F, applySeq ns (α.take i) Φ0 = some Φ ∧
        (∀ k, (∀ j (hj : j < i), α[j].node ≠ k) → Φ.val k = Φ0.val k) ∧
        (∀ j (hj : j < i), Φ.val α[j].node = α[j].post) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨Φ0, by simp, fun _ _ ↦ rfl, fun j hj ↦ (Nat.not_lt_zero j hj).elim⟩
    | succ i ih =>
      intro hi1
      have hi : i < α.length := hi1
      obtain ⟨Φ, hseq, hfree, hdone⟩ := ih (Nat.le_of_lt hi)
      let τ := α[i]
      have hτ_mem : τ ∈ α := List.getElem_mem hi
      have hτ_not_pre : ∀ j (hj : j < i), α[j].node ≠ τ.node := by
        intro j hj
        exact (nodup_map_iff_forall_idx.mp hnodup) j i (Nat.lt_trans hj hi) hi hj
      have hτ_pre : Φ.val τ.node = τ.pre := by
        rw [hfree τ.node hτ_not_pre]
        exact hval0_mem τ hτ_mem
      have hτ_app : τ.Applicable ns Φ := by
        rw [Cmd.applicable_def]
        refine ⟨hτ_pre, fun p c hpc hc ↦ ?_⟩
        rcases hc with ⟨rfl, _⟩ | ⟨hc_ne, hc_empty⟩
        · have hp_ne : p ≠ τ.node := ns.parent_ne_self hpc
          refine Or.inr ⟨hp_ne, ?_⟩
          by_cases hpmem : ∃ j, ∃ (hj : j < α.length), α[j].node = p
          · obtain ⟨j, hj, hjp⟩ := hpmem
            let σ := α[j]
            have hσ_mem : σ ∈ α := List.getElem_mem hj
            have hcomp : ns.Comparable σ.node τ.node :=
              (ns.comparable_def _ _).mpr (Or.inl (ns.isAncEq_of_parent (hjp ▸ hpc)))
            rcases chainConnected_parent_adjacent ns (hconn hσ_mem hτ_mem hcomp)
                (hjp ▸ hpc) with hex | hex
            · have hji : j < i := hhon hj hi hex
              have hσ_post : σ.post = .dir := by
                rw [execOrder_def] at hex
                rcases hex with ⟨hpc', _⟩ | ⟨_, _, hσpost, _⟩
                · exact (ns.isAnc_irrefl σ.node (ns.isAnc_trans
                    (ns.isAnc_of_parent (hjp ▸ hpc)) (ns.isAnc_of_parent hpc'))).elim
                · cases h' : σ.post with
                  | empty => simp [h'] at hσpost
                  | file _ => simp [h'] at hσpost
                  | dir => rfl
              rw [← hjp, hdone j hji, hσ_post]
            · have hij : i < j := hhon hi hj hex
              have hσ_pre : σ.pre = .dir := by
                rw [execOrder_def] at hex
                rcases hex with ⟨_, _, _, hσpre, _⟩ | ⟨hpc', _⟩
                · cases h' : σ.pre with
                  | empty => simp [h'] at hσpre
                  | file _ => simp [h'] at hσpre
                  | dir => rfl
                · exact (ns.isAnc_irrefl σ.node (ns.isAnc_trans
                    (ns.isAnc_of_parent (hjp ▸ hpc)) (ns.isAnc_of_parent hpc'))).elim
              have hp_not_pre : ∀ m (hm : m < i), α[m].node ≠ p := by
                intro m hm heq
                have hmj : m ≠ j := by omega
                have := (nodup_map_iff_forall_idx.mp hnodup) m j (Nat.lt_trans hm hi) hj (by omega)
                exact this (heq.trans hjp.symm)
              rw [hfree p hp_not_pre, ← hjp]
              dsimp only [Φ0]
              rw [hval0_mem σ hσ_mem, hσ_pre]
          · have hp_not_mem : ∀ σ ∈ α, σ.node ≠ p := by
              intro σ hσ heq
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hσ
              exact hpmem ⟨j, hj, heq⟩
            have hp_not_pre : ∀ j (hj : j < i), α[j].node ≠ p :=
              fun j hj ↦ hp_not_mem α[j] (List.getElem_mem (Nat.lt_trans hj hi))
            rw [hfree p hp_not_pre]
            simp only [Φ0, val0, hfind_none hp_not_mem]
            exact ite_eq_left_iff.mpr fun hno ↦ (hno ⟨τ, hτ_mem, ns.isAnc_of_parent hpc⟩).elim
        · by_cases hp_eq : p = τ.node
          · subst hp_eq
            refine Or.inl ⟨rfl, ?_⟩
            by_cases hcmem : ∃ j, ∃ (hj : j < α.length), α[j].node = c
            · obtain ⟨j, hj, hjc⟩ := hcmem
              let σ := α[j]
              have hσ_mem : σ ∈ α := List.getElem_mem hj
              have hcomp : ns.Comparable τ.node σ.node :=
                (ns.comparable_def _ _).mpr (Or.inl (ns.isAncEq_of_parent (hjc ▸ hpc)))
              rcases chainConnected_parent_adjacent ns (hconn hτ_mem hσ_mem hcomp)
                  (hjc ▸ hpc) with hex | hex
              · have hij : i < j := hhon hi hj hex
                rw [execOrder_def] at hex
                rcases hex with ⟨hpc', _⟩ | ⟨_, _, _, hσpre, _⟩
                · exact (ns.isAnc_irrefl τ.node (ns.isAnc_trans (ns.isAnc_of_parent hpc)
                    (ns.isAnc_of_parent (hjc ▸ hpc')))).elim
                · have hσ_pre : σ.pre = .empty := by
                    cases h' : σ.pre with
                    | empty => rfl
                    | file _ => simp [h'] at hσpre
                    | dir => simp [h'] at hσpre
                  have hc_not_pre : ∀ m (hm : m < i), α[m].node ≠ c := by
                    intro m hm heq
                    have := (nodup_map_iff_forall_idx.mp hnodup) m j
                      (Nat.lt_trans hm hi) hj (by omega)
                    exact this (heq.trans hjc.symm)
                  exfalso; apply hc_empty
                  rw [hfree c hc_not_pre, ← hjc]
                  dsimp only [Φ0]
                  rw [hval0_mem σ hσ_mem, hσ_pre]
              · have hji : j < i := hhon hj hi hex
                have hσ_post : σ.post = .empty := by
                  rw [execOrder_def] at hex
                  rcases hex with ⟨_, _, hσpost, _⟩ | ⟨hpc', _⟩
                  · cases h' : σ.post with
                    | empty => rfl
                    | file _ => simp [h'] at hσpost
                    | dir => simp [h'] at hσpost
                  · exact (ns.isAnc_irrefl τ.node (ns.isAnc_trans (ns.isAnc_of_parent hpc)
                      (ns.isAnc_of_parent (hjc ▸ hpc')))).elim
                exfalso; apply hc_empty
                rw [← hjc, hdone j hji, hσ_post]
            · have hc_not_mem : ∀ σ ∈ α, σ.node ≠ c := by
                intro σ hσ heq
                obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hσ
                exact hcmem ⟨j, hj, heq⟩
              have hc_not_pre : ∀ j (hj : j < i), α[j].node ≠ c :=
                fun j hj ↦ hc_not_mem α[j] (List.getElem_mem (Nat.lt_trans hj hi))
              rw [hfree c hc_not_pre] at hc_empty
              have hcwit : ∃ ω ∈ α, ns.IsAnc c ω.node := by
                by_contra hno
                exact hc_empty (by simp [Φ0, val0, hfind_none hc_not_mem, hno])
              obtain ⟨ω, hω, hcω⟩ := hcwit
              have hτω := ns.isAnc_trans (ns.isAnc_of_parent hpc) hcω
              have hcomp : ns.Comparable τ.node ω.node :=
                (ns.comparable_def _ _).mpr (Or.inl (ns.isAncEq_of_isAnc hτω))
              obtain ⟨x, hx, hxc⟩ := chainConnected_between ns
                (hconn hτ_mem hω hcomp) (ns.isAnc_of_parent hpc) hcω
              exact (hc_not_mem x hx hxc).elim
          · exact Or.inr ⟨hp_eq, Φ.tree_prop hpc hc_empty⟩
      obtain ⟨Φ', hτ_cmd⟩ := applyCmd_of_applicable ns hτ_app
      refine ⟨Φ', ?_, ?_, ?_⟩
      · rw [List.take_succ_eq_append_getElem hi, applySeq_append, hseq, Option.bind_some,
          applySeq_singleton, hτ_cmd]
      · intro k hk
        rw [applyCmd_val_ne ns hτ_cmd (hk i (Nat.lt_succ_self i)).symm]
        exact hfree k (fun j hj ↦ hk j (Nat.lt_succ_of_lt hj))
      · intro j hj
        by_cases hji : j = i
        · subst hji; exact applyCmd_val_self ns hτ_cmd
        · have hj_lt : j < i := by omega
          have hne : α[j].node ≠ τ.node :=
            (nodup_map_iff_forall_idx.mp hnodup) j i (Nat.lt_trans hj_lt hi) hi hj_lt
          rw [applyCmd_val_ne ns hτ_cmd hne]
          exact hdone j hj_lt
  obtain ⟨Φ_end, hseq_end, _⟩ := hrun α.length (Nat.le_refl _)
  rw [List.take_length] at hseq_end
  rw [nonBreaking_iff_exists_some]
  exact ⟨Φ0, Φ_end, hseq_end⟩

/-- Theorem 1 (Syntactical characterization of canonical sequences): A sequence `α` is canonical
if and only if it has no null commands, acts on pairwise distinct nodes, honors `≪`, and is
`≪`-connected. -/
theorem thm_canonical (α : List (Cmd N F)) :
    IsCanonicalSeq ns α ↔
      (∀ σ ∈ α, ¬ σ.IsNull) ∧ (α.map Cmd.node).Nodup ∧
      HonorsExecOrder ns α ∧ ExecConnectedSeq ns α := by
  rw [isCanonicalSeq_def]
  constructor
  · rintro ⟨hnn, hnodup, hnb⟩
    exact ⟨hnn, hnodup, honorsExecOrder_of_canonical ns hnodup hnb,
      execConnected_of_canonical ns hnn hnodup hnb⟩
  · rintro ⟨hnn, hnodup, hhon, hconn⟩
    exact ⟨hnn, hnodup, canonical_of_syntax ns hnodup hhon hconn⟩

end

end Papers.arxiv_2210_04565
