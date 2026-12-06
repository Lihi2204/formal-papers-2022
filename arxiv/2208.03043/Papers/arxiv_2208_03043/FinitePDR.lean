module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Amat, Silvano Dal Zilio, Thomas
   Hujsa, "Property Directed Reachability for Generalized Petri Nets", arXiv:2208.03043,
   https://arxiv.org/abs/2208.03043, DOI: https://doi.org/10.1007/978-3-030-99524-9_28. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_03043.PDR
import Mathlib.Data.Finset.Max
import Mathlib.Order.Prod.Lex.Basic

/-!
# Concrete Deterministic PDR Algorithm and Termination for Finite Transition Systems

Formalization of the concrete deterministic PDR/IC3 algorithm (`prove`, `strengthen`,
`propagateClauses`, `generateClause`, `inductivelyGeneralize`, and `pushGeneralization`,
`main.tex:757-920`) and its termination and completeness proof for finite transition systems
(`main.tex:960-962`) of Nicolas Amat, Silvano Dal Zilio, and Thomas Hujsa, *"Property Directed
Reachability for Generalized Petri Nets"* (`arXiv:2208.03043`).

## Main definitions

- `Papers.arxiv_2208_03043.FiniteTS`: finite transition system `(S, lts, init, feared)`.
- `Papers.arxiv_2208_03043.FiniteCNFOARS`: concrete CNF clause-set OARS
  `(F₀, CL(F₁), …, CL(F_{k+1}))` over a finite state space `S`.
- `Papers.arxiv_2208_03043.FinitePDRConfig`: deterministic witness picker, 1-step witness
  generalizer, and unsat-core clause extractor.
- `Papers.arxiv_2208_03043.finitePDRProve`: concrete terminating `prove` loop mirroring
  `main.tex:757-920`.
- `Papers.arxiv_2208_03043.MarkedPetriNet.toFiniteTS`: restriction of a marked Petri net to a
  finite closed marking domain `S : Finset (Marking P)`.

## Main results

- `Papers.arxiv_2208_03043.FiniteCNFOARS.certificate_of_clauses_eq`: syntactic clause equality
  `CL(Fᵢ) = CL(F_{i+1})` yields a Certificate of Invariance (`main.tex:775-776`).
- `Papers.arxiv_2208_03043.finitePDRProve_sound_proved`,
  `Papers.arxiv_2208_03043.finitePDRProve_sound_refuted`: soundness of the concrete deterministic
  algorithm.
- `Papers.arxiv_2208_03043.finitePDRProve_complete_iff`: completeness and termination of
  `finitePDRProve` on every finite transition system (`main.tex:960-962`).
- `Papers.arxiv_2208_03043.petriNet_finiteDomain_pdr_complete`: completeness and termination for
  any marked Petri net restricted to a finite closed state space.
-/

public section

namespace Papers.arxiv_2208_03043

universe u v

/-! ### Finite Transition Systems and Invariance (`main.tex:960-962`) -/

/-- A finite labelled transition system equipped with initial states `𝕀` and feared states `𝔽`. -/
structure FiniteTS (S : Type u) (L : Type v) where
  /-- Underlying transition system (`Cslib.LTS`). -/
  lts : Cslib.LTS S L
  /-- Initial state set `𝕀`. -/
  init : Finset S
  /-- Feared state set `𝔽` (representing `ℙ = ¬𝔽`). -/
  feared : Finset S

namespace FiniteTS

variable {S : Type u} {L : Type v}

private theorem canReach_single (lts : Cslib.LTS S L) {x y : S} {a : L}
    (h : lts.Tr x a y) : lts.CanReach x y :=
  ⟨[a], Cslib.LTS.MTr.single lts h⟩

private theorem canReach_trans (lts : Cslib.LTS S L) {x y z : S}
    (h₁ : lts.CanReach x y) (h₂ : lts.CanReach y z) : lts.CanReach x z := by
  rcases h₁ with ⟨σ₁, hσ₁⟩
  rcases h₂ with ⟨σ₂, hσ₂⟩
  exact ⟨σ₁ ++ σ₂, hσ₁.comp lts hσ₂⟩

/-- Unlabelled one-step transition relation of `M`. -/
def step (M : FiniteTS S L) (x y : S) : Prop :=
  M.lts.UnlabelledTr x y

/-- Semantic characterization of `FiniteTS.step`. -/
theorem step_iff (M : FiniteTS S L) (x y : S) :
    M.step x y ↔ M.lts.UnlabelledTr x y := by rfl

/-- Safety property `ℙ = ¬𝔽` holds on all reachable states of `M`. -/
def IsInvariant (M : FiniteTS S L) : Prop :=
  ∀ s₀ ∈ M.init, ∀ s, M.lts.CanReach s₀ s → s ∉ M.feared

/-- Semantic characterization of `FiniteTS.IsInvariant`. -/
theorem isInvariant_iff (M : FiniteTS S L) :
    M.IsInvariant ↔ ∀ s₀ ∈ M.init, ∀ s, M.lts.CanReach s₀ s → s ∉ M.feared := by rfl

/-- Unsafe counterexample reachability: some feared state is reachable from `M.init`. -/
def ReachesFeared (M : FiniteTS S L) : Prop :=
  ∃ s₀ ∈ M.init, ∃ s' ∈ M.feared, M.lts.CanReach s₀ s'

/-- Semantic characterization of `FiniteTS.ReachesFeared`. -/
theorem reachesFeared_iff (M : FiniteTS S L) :
    M.ReachesFeared ↔ ∃ s₀ ∈ M.init, ∃ s' ∈ M.feared, M.lts.CanReach s₀ s' := by rfl

theorem isInvariant_iff_not_reachesFeared (M : FiniteTS S L) :
    M.IsInvariant ↔ ¬M.ReachesFeared :=
  ⟨fun hinv ⟨s₀, hs₀, s', hs', hreach⟩ ↦ hinv s₀ hs₀ s' hreach hs',
    fun hno s₀ hs₀ s hreach hs' ↦ hno ⟨s₀, hs₀, s, hs', hreach⟩⟩

/-- A Certificate of Invariance `R : Finset S` for `ℙ = ¬𝔽` on `M`. -/
def IsCertificateOfInvariance (M : FiniteTS S L) (R : Finset S) : Prop :=
  M.init ⊆ R ∧ (∀ x ∈ R, ∀ y, M.step x y → y ∈ R) ∧ Disjoint R M.feared

/-- Semantic characterization of `FiniteTS.IsCertificateOfInvariance`. -/
theorem isCertificateOfInvariance_iff (M : FiniteTS S L) (R : Finset S) :
    M.IsCertificateOfInvariance R ↔
      M.init ⊆ R ∧ (∀ x ∈ R, ∀ y, M.step x y → y ∈ R) ∧ Disjoint R M.feared := by rfl

/-- Soundness of a finite Certificate of Invariance (Lemma 1 specialized to `FiniteTS`). -/
theorem certificate_of_invariance (M : FiniteTS S L) {R : Finset S}
    (hcert : M.IsCertificateOfInvariance R) : M.IsInvariant := by
  rcases hcert with ⟨hinit, hstep, hdisj⟩
  intro s₀ hs₀ s ⟨σ, hσ⟩
  have hmem : s ∈ R := by
    have hs₀R : s₀ ∈ R := hinit hs₀
    clear hs₀
    induction hσ with
    | refl => exact hs₀R
    | @stepL x a y τ z htr _ ih =>
      exact ih (hstep x hs₀R y ⟨a, htr⟩)
  exact Finset.disjoint_left.mp hdisj hmem

end FiniteTS

/-! ### Finite-State CNF-OARS (`main.tex:723-740`) -/

section FinitePDR

variable {S : Type u} {L : Type v} [Fintype S] [DecidableEq S]

/-- Positive frame semantics `Fᵢ = ⋂_{cl ∈ CL(Fᵢ)} cl` (`main.tex:735-737`). -/
def evalFiniteClauses (cls : Finset (Finset S)) : Finset S :=
  Finset.univ.filter fun x ↦ ∀ cl ∈ cls, x ∈ cl

theorem mem_evalFiniteClauses {cls : Finset (Finset S)} {x : S} :
    x ∈ evalFiniteClauses cls ↔ ∀ cl ∈ cls, x ∈ cl := by
  simp [evalFiniteClauses]

theorem evalFiniteClauses_mono {cls₁ cls₂ : Finset (Finset S)} (h : cls₂ ⊆ cls₁) :
    evalFiniteClauses cls₁ ⊆ evalFiniteClauses cls₂ := by
  intro x hx
  rw [mem_evalFiniteClauses] at hx ⊢
  intro cl hcl
  exact hx cl (h hcl)

/-- Concrete CNF clause-set OARS `(F₀, CL(F₁), …, CL(F_{k+1}))` of depth `k + 1` on `M`
(`main.tex:723-740`). -/
structure FiniteCNFOARS (M : FiniteTS S L) (k : ℕ) where
  /-- Clause sets `CL(F₁), …, CL(F_{k+1})` indexed by `Fin (k + 1)`. -/
  clauses : Fin (k + 1) → Finset (Finset S)
  /-- Clause inclusion `CL(F_{i+1}) ⊆ CL(Fᵢ)` (`main.tex:738-740`). -/
  clauses_anti : ∀ i : Fin k, clauses i.succ ⊆ clauses i.castSucc
  /-- Safety clause `ℙ = univ \ feared` is present in every positive frame. -/
  feared_mem : ∀ i : Fin (k + 1), (Finset.univ \ M.feared) ∈ clauses i
  /-- Initial safety `M.init ∩ M.feared = ∅`. -/
  init_safe : Disjoint M.init M.feared
  /-- Initial containment `M.init ⊆ F₁`. -/
  init_le_one : M.init ⊆ evalFiniteClauses (clauses 0)
  /-- Initial consecution from `F₀ = M.init` to `F₁`. -/
  init_consec : ∀ x ∈ M.init, ∀ y, M.step x y → y ∈ evalFiniteClauses (clauses 0)
  /-- Consecution from `Fᵢ` to `F_{i+1}` for `1 ≤ i ≤ k`. -/
  consec : ∀ i : Fin k,
    ∀ x ∈ evalFiniteClauses (clauses i.castSucc),
      ∀ y, M.step x y → y ∈ evalFiniteClauses (clauses i.succ)

namespace FiniteCNFOARS

variable {M : FiniteTS S L} {k : ℕ}

/-- Positive frame `F_{i+1}` (`0 ≤ i ≤ k`). -/
def posFrame (C : FiniteCNFOARS M k) (i : Fin (k + 1)) : Finset S :=
  evalFiniteClauses (C.clauses i)

/-- Unfolding lemma for `FiniteCNFOARS.posFrame`. -/
theorem posFrame_def (C : FiniteCNFOARS M k) (i : Fin (k + 1)) :
    C.posFrame i = evalFiniteClauses (C.clauses i) := by rfl

/-- Frame `Fⱼ` for `0 ≤ j ≤ k + 1` (`F₀ = M.init`, `F_{i+1} = C.posFrame i`). -/
def frame (C : FiniteCNFOARS M k) : Fin (k + 2) → Finset S :=
  Fin.cons M.init C.posFrame

@[simp]
theorem frame_zero (C : FiniteCNFOARS M k) : C.frame 0 = M.init := by rfl

@[simp]
theorem frame_succ (C : FiniteCNFOARS M k) (i : Fin (k + 1)) :
    C.frame i.succ = C.posFrame i := by rfl

theorem posFrame_safe (C : FiniteCNFOARS M k) (i : Fin (k + 1)) :
    Disjoint (C.posFrame i) M.feared := by
  rw [Finset.disjoint_left]
  intro x hx hfx
  rw [posFrame, mem_evalFiniteClauses] at hx
  have hs := hx _ (C.feared_mem i)
  exact (Finset.mem_sdiff.mp hs).2 hfx

theorem frame_mono (C : FiniteCNFOARS M k) (i : Fin (k + 1)) :
    C.frame i.castSucc ⊆ C.frame i.succ := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simpa [frame, posFrame] using C.init_le_one
  · exact evalFiniteClauses_mono (C.clauses_anti j)

theorem frame_mono_le (C : FiniteCNFOARS M k) {i j : Fin (k + 2)} (hij : i ≤ j) :
    C.frame i ⊆ C.frame j := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hij)
  clear hij
  induction d generalizing i with
  | zero =>
    have heq : i = j := Fin.ext (by omega)
    exact heq ▸ Finset.Subset.rfl
  | succ d ih =>
    have hi : i.val < k + 1 := by have := j.isLt; omega
    let i' : Fin (k + 1) := ⟨i.val, hi⟩
    have hcs : i'.castSucc = i := Fin.ext rfl
    have hd' : j.val = i'.succ.val + d := by simp [i']; omega
    exact (hcs ▸ C.frame_mono i').trans (ih (i := i'.succ) hd')

theorem frame_safe (C : FiniteCNFOARS M k) (i : Fin (k + 2)) :
    Disjoint (C.frame i) M.feared := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · exact C.init_safe
  · exact C.posFrame_safe j

theorem frame_consec (C : FiniteCNFOARS M k) (i : Fin (k + 1)) :
    ∀ x ∈ C.frame i.castSucc, ∀ y, M.step x y → y ∈ C.frame i.succ := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simpa [frame, posFrame] using C.init_consec
  · exact C.consec j

/-- OARS over-approximation: any state reachable from `M.init` in at most `i` steps lies in
`C.frame i`. -/
theorem overApprox (C : FiniteCNFOARS M k) {s₀ s : S} {σ : List L}
    (hs₀ : s₀ ∈ M.init) (hσ : M.lts.MTr s₀ σ s) (i : Fin (k + 2)) (hlen : σ.length ≤ i.val) :
    s ∈ C.frame i := by
  have haux : ∀ (n : ℕ) (hn : n ≤ k + 1) {s' : S} {τ : List L},
      M.lts.MTr s₀ τ s' → τ.length = n → s' ∈ C.frame ⟨n, Nat.lt_succ_of_le hn⟩ := by
    intro n
    induction n with
    | zero =>
      intro hn s' τ hτ hlen0
      cases τ with
      | nil =>
        have heq : s₀ = s' := Cslib.LTS.MTr.nil_eq M.lts hτ
        simpa [frame_zero] using heq ▸ hs₀
      | cons _ _ => simp at hlen0
    | succ n ih =>
      intro hn s' τ hτ hlenS
      rcases List.eq_nil_or_concat τ with rfl | ⟨τ', a, rfl⟩
      · simp at hlenS
      · rw [List.concat_eq_append] at hτ hlenS
        rw [List.length_append, List.length_singleton] at hlenS
        have hlen' : τ'.length = n := by omega
        obtain ⟨s₁, hτ', hlast⟩ := Cslib.LTS.MTr.split hτ
        have htr : M.step s₁ s' :=
          ⟨a, Cslib.LTS.MTr.single_invert M.lts s₁ a s' hlast⟩
        have hs₁ : s₁ ∈ C.frame ⟨n, Nat.lt_succ_of_le (Nat.le_of_succ_le hn)⟩ :=
          ih (Nat.le_of_succ_le hn) hτ' hlen'
        exact C.frame_consec ⟨n, hn⟩ s₁ hs₁ s' htr
  have hlen_le : σ.length ≤ k + 1 := le_trans hlen (Nat.le_of_lt_succ i.isLt)
  have hs_len : s ∈ C.frame ⟨σ.length, Nat.lt_succ_of_le hlen_le⟩ :=
    haux σ.length hlen_le hσ rfl
  exact C.frame_mono_le (show (⟨σ.length, _⟩ : Fin (k + 2)) ≤ i from hlen) hs_len

/-- Syntactic clause equality `CL(Fᵢ) = CL(F_{i+1})` yields a Certificate of Invariance and proves
`M.IsInvariant` (`main.tex:751-753`, `775-776`). -/
theorem certificate_of_clauses_eq (C : FiniteCNFOARS M k) (i : Fin k)
    (heq : C.clauses i.castSucc = C.clauses i.succ) :
    M.IsCertificateOfInvariance (C.posFrame i.castSucc) ∧ M.IsInvariant := by
  have hframe_eq : C.posFrame i.succ = C.posFrame i.castSucc := by
    simp [posFrame, heq]
  have hcert : M.IsCertificateOfInvariance (C.posFrame i.castSucc) := by
    refine ⟨?_, ?_, C.posFrame_safe i.castSucc⟩
    · exact C.frame_mono_le (Fin.zero_le i.castSucc.succ)
    · intro x hx y hstep
      exact hframe_eq ▸ C.consec i x hx y hstep
  exact ⟨hcert, M.certificate_of_invariance hcert⟩

/-- Initial depth-1 `FiniteCNFOARS` (`F₀ = init`, `F₁ = univ \ feared`, `main.tex:769`). -/
def initOARS (M : FiniteTS S L) (hinit : Disjoint M.init M.feared)
    (hstep : ∀ x ∈ M.init, ∀ y, M.step x y → y ∉ M.feared) :
    FiniteCNFOARS M 0 where
  clauses := fun _ ↦ {Finset.univ \ M.feared}
  clauses_anti := fun i ↦ Fin.elim0 i
  feared_mem := fun _ ↦ Finset.mem_singleton_self _
  init_safe := hinit
  init_le_one := by
    intro x hx
    rw [mem_evalFiniteClauses]
    intro cl hcl
    rw [Finset.mem_singleton.mp hcl]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hinit hx⟩
  init_consec := by
    intro x hx y hy
    rw [mem_evalFiniteClauses]
    intro cl hcl
    rw [Finset.mem_singleton.mp hcl]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hstep x hx y hy⟩
  consec := fun i ↦ Fin.elim0 i

/-- Clause strengthening (`proc:generate_clause`, `main.tex:843-854`): inserts `cl` into
`CL(F₁), …, CL(F_{min(i+1, k+1)})`. -/
def strengthenFrame (C : FiniteCNFOARS M k) (i : Fin (k + 2)) (cl : Finset S)
    (hinitCl : M.init ⊆ cl)
    (hrelInd : ∀ x ∈ C.frame i ∩ cl, ∀ y, M.step x y → y ∈ cl) :
    FiniteCNFOARS M k where
  clauses := fun j ↦ if j.val ≤ i.val then insert cl (C.clauses j) else C.clauses j
  clauses_anti := fun j c hc ↦ by
    by_cases h1 : j.succ.val ≤ i.val
    · have h0 : j.castSucc.val ≤ i.val := by
        simp only [Fin.val_castSucc, Fin.val_succ] at *; omega
      simp only [h1, ↓reduceIte, Finset.mem_insert] at hc
      simp only [h0, ↓reduceIte, Finset.mem_insert]
      rcases hc with rfl | hc
      · exact Or.inl rfl
      · exact Or.inr (C.clauses_anti j hc)
    · simp only [h1, ↓reduceIte] at hc
      split_ifs with h0
      · exact Finset.mem_insert_of_mem (C.clauses_anti j hc)
      · exact C.clauses_anti j hc
  feared_mem := fun j ↦ by
    split_ifs
    · exact Finset.mem_insert_of_mem (C.feared_mem j)
    · exact C.feared_mem j
  init_safe := C.init_safe
  init_le_one := by
    intro x hx
    rw [mem_evalFiniteClauses]
    intro c hc
    split_ifs at hc with h0
    · rcases Finset.mem_insert.mp hc with rfl | hc
      · exact hinitCl hx
      · exact (mem_evalFiniteClauses.mp (C.init_le_one hx)) c hc
    · exact (mem_evalFiniteClauses.mp (C.init_le_one hx)) c hc
  init_consec := by
    intro x hx y hstep
    rw [mem_evalFiniteClauses]
    intro c hc
    split_ifs at hc with h0
    · rcases Finset.mem_insert.mp hc with rfl | hc
      · exact hrelInd x (Finset.mem_inter.mpr
          ⟨C.frame_mono_le (Fin.zero_le i) hx, hinitCl hx⟩) y hstep
      · exact (mem_evalFiniteClauses.mp (C.init_consec x hx y hstep)) c hc
    · exact (mem_evalFiniteClauses.mp (C.init_consec x hx y hstep)) c hc
  consec := fun j x hx y hstep ↦ by
    rw [mem_evalFiniteClauses] at hx ⊢
    have hx_old : x ∈ C.posFrame j.castSucc := by
      rw [posFrame, mem_evalFiniteClauses]
      intro c₀ hc₀
      by_cases hj : j.castSucc.val ≤ i.val
      · exact hx c₀ (by simp only [hj, ↓reduceIte]; exact Finset.mem_insert_of_mem hc₀)
      · exact hx c₀ (by simp only [hj, ↓reduceIte]; exact hc₀)
    have hy_old : y ∈ C.posFrame j.succ := C.consec j x hx_old y hstep
    intro c₀ hc₀
    by_cases hj1 : j.succ.val ≤ i.val
    · have hj0 : j.castSucc.val ≤ i.val := by
        simp only [Fin.val_castSucc, Fin.val_succ] at *; omega
      simp only [hj1, ↓reduceIte, Finset.mem_insert] at hc₀
      rcases hc₀ with hceq | hc₀
      · have hx_cl : x ∈ cl :=
          hx cl (by simp only [hj0, ↓reduceIte]; exact Finset.mem_insert_self _ _)
        have hji : j.castSucc.succ ≤ i := Fin.le_def.mpr hj1
        have hx_i : x ∈ C.frame i := C.frame_mono_le hji hx_old
        exact hceq ▸ hrelInd x (Finset.mem_inter.mpr ⟨hx_i, hx_cl⟩) y hstep
      · exact (mem_evalFiniteClauses.mp hy_old) c₀ hc₀
    · simp only [hj1, ↓reduceIte] at hc₀
      exact (mem_evalFiniteClauses.mp hy_old) c₀ hc₀

theorem strengthenFrame_frame_subset (C : FiniteCNFOARS M k) (i : Fin (k + 2)) (cl : Finset S)
    (hinitCl : M.init ⊆ cl)
    (hrelInd : ∀ x ∈ C.frame i ∩ cl, ∀ y, M.step x y → y ∈ cl) (j : Fin (k + 2)) :
    (C.strengthenFrame i cl hinitCl hrelInd).frame j ⊆ C.frame j := by
  refine Fin.cases (fun _ hx ↦ hx) (fun m x hx ↦ ?_) j
  simp only [frame_succ, posFrame, strengthenFrame, mem_evalFiniteClauses] at hx ⊢
  intro c hc
  have hmem : c ∈ C.clauses m := hc
  split_ifs at hx
  · exact hx c (Finset.mem_insert_of_mem hmem)
  · exact hx c hmem

theorem strengthenFrame_posFrame_subset_cl (C : FiniteCNFOARS M k) (i : Fin (k + 2))
    (cl : Finset S) (hinitCl : M.init ⊆ cl)
    (hrelInd : ∀ x ∈ C.frame i ∩ cl, ∀ y, M.step x y → y ∈ cl)
    (j : Fin (k + 1)) (hj : j.val ≤ i.val) :
    (C.strengthenFrame i cl hinitCl hrelInd).posFrame j ⊆ cl := by
  intro x hx
  have hx' : x ∈ evalFiniteClauses ((C.strengthenFrame i cl hinitCl hrelInd).clauses j) := hx
  rw [mem_evalFiniteClauses] at hx'
  exact hx' cl (by simp only [strengthenFrame, hj, ↓reduceIte]; exact Finset.mem_insert_self _ _)

/-- Frame extension (`fun:prove`, `main.tex:771-778`): appends `F_{k+2} = univ \ feared` once
`F_{k+1}` cannot reach `feared` in one step. -/
def extendFrame (C : FiniteCNFOARS M k)
    (hstrong : ∀ x ∈ C.posFrame (Fin.last k), ∀ y, M.step x y → y ∉ M.feared) :
    FiniteCNFOARS M (k + 1) where
  clauses := Fin.snoc C.clauses {Finset.univ \ M.feared}
  clauses_anti := fun i ↦ by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have hcs : (Fin.last k).castSucc = Fin.castSucc (Fin.last k) := rfl
      rw [hcs, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
      intro cl hcl
      rw [Finset.mem_singleton.mp hcl]
      exact C.feared_mem (Fin.last k)
    · have hsc : j.castSucc.succ = j.succ.castSucc := rfl
      rw [hsc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact C.clauses_anti j
  feared_mem := fun i ↦ by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [Fin.snoc_last]
      exact Finset.mem_singleton_self _
    · rw [Fin.snoc_castSucc]
      exact C.feared_mem j
  init_safe := C.init_safe
  init_le_one := by
    have h0 : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := rfl
    rw [h0, Fin.snoc_castSucc]
    exact C.init_le_one
  init_consec := by
    have h0 : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := rfl
    rw [h0, Fin.snoc_castSucc]
    exact C.init_consec
  consec := fun i ↦ by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have hcs : (Fin.last k).castSucc = Fin.castSucc (Fin.last k) := rfl
      rw [hcs, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
      intro x hx y hstep
      rw [mem_evalFiniteClauses]
      intro cl hcl
      rw [Finset.mem_singleton.mp hcl]
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hstrong x hx y hstep⟩
    · have hsc : j.castSucc.succ = j.succ.castSucc := rfl
      rw [hsc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact C.consec j

/-- Propagate all consecutive clauses from level `i` into level `i + 1` (`proc:propagate_clauses`,
`main.tex:831-841`). -/
def propagateStep [DecidableRel M.step] (C : FiniteCNFOARS M k) (i : Fin k) :
    FiniteCNFOARS M k where
  clauses := fun j ↦
    if j = i.succ then
      C.clauses j ∪ (C.clauses i.castSucc).filter
        (fun cl ↦ ∀ x ∈ C.posFrame i.castSucc, ∀ y, M.step x y → y ∈ cl)
    else C.clauses j
  clauses_anti := fun j cl hcl ↦ by
    by_cases hj1 : j.succ = i.succ
    · have hji : j = i := Fin.succ_injective k hj1
      subst hji
      have hne : j.castSucc ≠ j.succ := Fin.ne_of_lt j.castSucc_lt_succ
      simp only [↓reduceIte, Finset.mem_union, Finset.mem_filter] at hcl
      simp only [hne, ↓reduceIte]
      rcases hcl with hcl | ⟨hcl, _⟩
      · exact C.clauses_anti j hcl
      · exact hcl
    · simp only [hj1, ↓reduceIte] at hcl
      split_ifs with hj0
      · exact Finset.mem_union_left _ (C.clauses_anti j hcl)
      · exact C.clauses_anti j hcl
  feared_mem := fun j ↦ by
    split_ifs
    · exact Finset.mem_union_left _ (C.feared_mem j)
    · exact C.feared_mem j
  init_safe := C.init_safe
  init_le_one := by
    have hne : (0 : Fin (k + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
    simpa [hne] using C.init_le_one
  init_consec := by
    have hne : (0 : Fin (k + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
    simpa [hne] using C.init_consec
  consec := fun j x hx y hstep ↦ by
    rw [mem_evalFiniteClauses] at hx ⊢
    have hx_old : x ∈ C.posFrame j.castSucc := by
      rw [posFrame, mem_evalFiniteClauses]
      intro cl hcl
      by_cases hj0 : j.castSucc = i.succ
      · exact hx cl (by simp only [hj0, ↓reduceIte]; exact Finset.mem_union_left _ (hj0 ▸ hcl))
      · exact hx cl (by simp only [hj0, ↓reduceIte]; exact hcl)
    have hy_old : y ∈ C.posFrame j.succ := C.consec j x hx_old y hstep
    intro cl hcl
    by_cases hj1 : j.succ = i.succ
    · have hji : j = i := Fin.succ_injective k hj1
      subst hji
      simp only [↓reduceIte, Finset.mem_union, Finset.mem_filter] at hcl
      rcases hcl with hcl | ⟨_, hcon⟩
      · exact (mem_evalFiniteClauses.mp hy_old) cl hcl
      · exact hcon x hx_old y hstep
    · simp only [hj1, ↓reduceIte] at hcl
      exact (mem_evalFiniteClauses.mp hy_old) cl hcl

theorem propagateStep_clauses_unchanged_of_le [DecidableRel M.step] (C : FiniteCNFOARS M k)
    (i : Fin k) (j : Fin (k + 1)) (hle : j.val ≤ i.val) :
    (C.propagateStep i).clauses j = C.clauses j := by
  have hne : j ≠ i.succ := by
    intro heq
    have hv := congrArg Fin.val heq
    simp only [Fin.val_succ] at hv
    omega
  change (if j = i.succ then _ else C.clauses j) = C.clauses j
  exact ite_eq_right (fun h ↦ absurd h hne)

theorem propagateStep_clauses_eq_of_frame_eq [DecidableRel M.step] (C : FiniteCNFOARS M k)
    (i : Fin k)
    (heq : (C.propagateStep i).posFrame i.castSucc = (C.propagateStep i).posFrame i.succ) :
    (C.propagateStep i).clauses i.castSucc = (C.propagateStep i).clauses i.succ := by
  apply Finset.Subset.antisymm _ ((C.propagateStep i).clauses_anti i)
  intro cl hcl
  have hne : i.castSucc ≠ i.succ := Fin.ne_of_lt i.castSucc_lt_succ
  simp only [propagateStep, hne, ↓reduceIte] at hcl
  simp only [propagateStep, ↓reduceIte, Finset.mem_union, Finset.mem_filter]
  right
  refine ⟨hcl, fun x hx y hstep ↦ ?_⟩
  have hx' : x ∈ (C.propagateStep i).posFrame i.castSucc := by
    simpa [posFrame, propagateStep, hne] using hx
  have hy' : y ∈ (C.propagateStep i).posFrame i.succ :=
    (C.propagateStep i).consec i x hx' y hstep
  rw [← heq, posFrame, mem_evalFiniteClauses] at hy'
  exact hy' cl (by simpa [propagateStep, hne] using hcl)

/-- Forward loop of `propagateClauses` over levels `i = 0, …, k - 1` (`main.tex:831-841`). -/
def propagateClausesAux [DecidableRel M.step] :
    (n : ℕ) → n ≤ k → FiniteCNFOARS M k → FiniteCNFOARS M k
  | 0, _, C => C
  | n + 1, hn, C =>
    let C₁ := propagateClausesAux n (Nat.le_of_succ_le hn) C
    C₁.propagateStep ⟨n, hn⟩

theorem propagateClausesAux_clauses_frozen [DecidableRel M.step]
    (m n : ℕ) (hm : m ≤ k) (hn : n ≤ k) (hmn : m ≤ n) (C : FiniteCNFOARS M k)
    (j : Fin (k + 1)) (hj : j.val ≤ m) :
    (propagateClausesAux n hn C).clauses j = (propagateClausesAux m hm C).clauses j := by
  induction n with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0
    rfl
  | succ n ih =>
    by_cases hle : m ≤ n
    · have h1 := ih (Nat.le_of_succ_le hn) hle
      have h2 := propagateStep_clauses_unchanged_of_le
        (propagateClausesAux n (Nat.le_of_succ_le hn) C) ⟨n, hn⟩ j (by simp; omega)
      exact h2.trans h1
    · have hm_eq : m = n + 1 := by omega
      subst hm_eq
      rfl

/-- Full `propagateClauses` (`proc:propagate_clauses`, `main.tex:831-841`). -/
def propagateClauses [DecidableRel M.step] (C : FiniteCNFOARS M k) : FiniteCNFOARS M k :=
  propagateClausesAux k le_rfl C

/-- Key completeness property of `propagateClauses`: if two consecutive positive frames become
semantically equal after propagation, their clause sets are syntactically equal
`CL(Fᵢ) = CL(F_{i+1})` (`main.tex:775`). -/
theorem propagateClauses_clauses_eq_of_frame_eq [DecidableRel M.step] (C : FiniteCNFOARS M k)
    (i : Fin k)
    (heq : (C.propagateClauses).posFrame i.castSucc = (C.propagateClauses).posFrame i.succ) :
    (C.propagateClauses).clauses i.castSucc = (C.propagateClauses).clauses i.succ := by
  let Cmid := propagateClausesAux (i.val + 1) i.isLt C
  have hfreeze0 : (C.propagateClauses).clauses i.castSucc = Cmid.clauses i.castSucc :=
    propagateClausesAux_clauses_frozen (i.val + 1) k i.isLt le_rfl i.isLt C i.castSucc
      (by simp)
  have hfreeze1 : (C.propagateClauses).clauses i.succ = Cmid.clauses i.succ :=
    propagateClausesAux_clauses_frozen (i.val + 1) k i.isLt le_rfl i.isLt C i.succ
      (by simp)
  have hframe_eq : Cmid.posFrame i.castSucc = Cmid.posFrame i.succ := by
    simpa [posFrame, hfreeze0, hfreeze1] using heq
  rw [hfreeze0, hfreeze1]
  exact propagateStep_clauses_eq_of_frame_eq
    (propagateClausesAux i.val (Nat.le_of_lt i.isLt) C) i hframe_eq

end FiniteCNFOARS

/-! ### Deterministic Concrete PDR Procedures (`main.tex:757-920`) -/

/-- Deterministic oracle/strategy configuration for finite-state PDR (`main.tex:757-920`). -/
structure FinitePDRConfig (M : FiniteTS S L) [DecidableRel M.step] where
  /-- Deterministic selection of a witness pair `(m, m')` from a nonempty finite set. -/
  pickPair : ∀ A : Finset (S × S), A.Nonempty → { p : S × S // p ∈ A }
  /-- Deterministic selection of an obligation `(s, n)` from a nonempty finite set. -/
  pickObligation : ∀ A : Finset (Finset S × ℕ), A.Nonempty → { p : Finset S × ℕ // p ∈ A }
  /-- 1-step witness generalization (`main.tex:816`, `912`). -/
  generalizeWitness : ∀ (m : S) (target : Finset S),
    (∃ m' ∈ target, M.step m m') →
    { G : Finset S // m ∈ G ∧ ∀ x ∈ G, ∃ y ∈ target, M.step x y }
  /-- Unsat-core clause extraction (`proc:generate_clause`, `main.tex:848`). -/
  extractClause : ∀ (frame s : Finset S),
    Disjoint M.init s →
    (∀ x ∈ frame \ s, ∀ y, M.step x y → y ∉ s) →
    { cl : Finset S // Disjoint s cl ∧ M.init ⊆ cl ∧
      ∀ x ∈ frame ∩ cl, ∀ y, M.step x y → y ∈ cl }

/-- Default configuration using `Classical.choose`, singleton generalization `{m}`, and exact
blocking clause `univ \ s`. -/
noncomputable def FinitePDRConfig.classical (M : FiniteTS S L) [DecidableRel M.step] :
    FinitePDRConfig M where
  pickPair A hA := ⟨hA.choose, hA.choose_spec⟩
  pickObligation A hA := ⟨hA.choose, hA.choose_spec⟩
  generalizeWitness m _ h := ⟨{m}, Finset.mem_singleton_self m, fun x hx ↦ by
    rw [Finset.mem_singleton.mp hx]
    exact h⟩
  extractClause _ s hinit hstep :=
    ⟨Finset.univ \ s, disjoint_sdiff_self_right,
      Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, hinit⟩,
      fun x hx y hxy ↦ by
        rw [Finset.mem_inter] at hx
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hstep x (Finset.mem_sdiff.mpr ⟨hx.1,
          (Finset.mem_sdiff.mp hx.2).2⟩) y hxy⟩⟩

/-- Output of the finite-state deterministic PDR algorithm (`main.tex:763`). -/
inductive FinitePDRResult (S : Type u) : Type u
  /-- Terminated with an inductive invariant certificate `R` (`prove` returns `⊤`). -/
  | proved (R : Finset S)
  /-- Terminated with a reachable counterexample (`prove` returns `⊥`). -/
  | refuted
  deriving DecidableEq

/-- Output of `inductivelyGeneralize` (`main.tex:883-898`). -/
private structure IndGenOut {M : FiniteTS S L} {k : ℕ}
    (C : FiniteCNFOARS M k) (s : Finset S) (start : ℕ) where
  next : FiniteCNFOARS M k
  lvl : ℕ
  hlvl_lo : start - 1 ≤ lvl
  hlvl_hi : lvl ≤ k + 1
  hsub : ∀ j : Fin (k + 2), next.frame j ⊆ C.frame j
  hblocked : ∀ j : Fin (k + 1), j.val ≤ lvl → Disjoint (next.posFrame j) s
  hconsec : ∀ hlt : lvl < k + 1,
    ∀ x ∈ next.frame ⟨lvl, by omega⟩, ∀ y ∈ s, ¬(x = y ∨ M.step x y)

/-- Concrete `generateClause` (`proc:generate_clause`, `main.tex:843-854`). -/
private def finiteGenerateClause {M : FiniteTS S L}
    [DecidableRel M.step] (cfg : FinitePDRConfig M) {k : ℕ} (C : FiniteCNFOARS M k)
    (s : Finset S) (i : Fin (k + 2))
    (hinit : Disjoint M.init s)
    (hunsat : ∀ x ∈ C.frame i \ s, ∀ y, M.step x y → y ∉ s) :
    { cl : Finset S // Disjoint s cl ∧ M.init ⊆ cl ∧
      ∀ x ∈ C.frame i ∩ cl, ∀ y, M.step x y → y ∈ cl } :=
  cfg.extractClause (C.frame i) s hinit hunsat

private def finiteIndGenLoop {M : FiniteTS S L}
    [DecidableRel M.step] (cfg : FinitePDRConfig M) {k : ℕ} (C : FiniteCNFOARS M k)
    (s : Finset S) (start : ℕ) (hstart : 1 ≤ start) (hstart_le : start ≤ k + 2)
    (hinit : Disjoint M.init s)
    (hpre : ∀ x ∈ C.frame ⟨start - 1, by omega⟩, ∀ y ∈ s, ¬(x = y ∨ M.step x y))
    (i : ℕ) (hi_lo : start ≤ i) (hi_hi : i ≤ k + 2)
    (hinv : ∀ x ∈ C.frame ⟨i - 1, by omega⟩ \ s, ∀ y ∈ s, ¬M.step x y) :
    IndGenOut C s start :=
  if hlt : i < k + 2 then
    let fi : Fin (k + 2) := ⟨i, hlt⟩
    let witnesses := (C.frame fi \ s).filter (fun x ↦ ∃ y ∈ s, M.step x y)
    if hw : witnesses.Nonempty then
      let iPred : Fin (k + 2) := ⟨i - 1, by omega⟩
      let cl := finiteGenerateClause cfg C s iPred hinit (fun x hx y hstep hy ↦
        hinv x hx y hy hstep)
      let C' := C.strengthenFrame iPred cl.1 cl.2.2.1 cl.2.2.2
      { next := C'
        lvl := i - 1
        hlvl_lo := by omega
        hlvl_hi := by omega
        hsub := fun j ↦ C.strengthenFrame_frame_subset iPred cl.1 cl.2.2.1 cl.2.2.2 j
        hblocked := fun j hj ↦
          Finset.disjoint_of_subset_left
            (C.strengthenFrame_posFrame_subset_cl iPred cl.1 cl.2.2.1 cl.2.2.2 j
              (by dsimp [iPred]; exact hj))
            cl.2.1.symm
        hconsec := fun hlt' x hx y hy hstep ↦ by
          by_cases hi1 : i - 1 = 0
          · have hfi0 : (⟨i - 1, by omega⟩ : Fin (k + 2)) = ⟨start - 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            have hx0 : x ∈ C.frame ⟨start - 1, by omega⟩ := by
              rw [← hfi0]
              exact C.strengthenFrame_frame_subset iPred cl.1 cl.2.2.1 cl.2.2.2 _ hx
            exact hpre x hx0 y hy hstep
          · have hjpos : (⟨i - 1, by omega⟩ : Fin (k + 2)) =
                (⟨i - 2, by omega⟩ : Fin (k + 1)).succ := Fin.ext (by dsimp; omega)
            have hdisj : Disjoint (C'.posFrame ⟨i - 2, by omega⟩) s :=
              Finset.disjoint_of_subset_left
                (C.strengthenFrame_posFrame_subset_cl iPred cl.1 cl.2.2.1 cl.2.2.2
                  ⟨i - 2, by omega⟩ (by dsimp [iPred]; omega))
                cl.2.1.symm
            have hx_s : x ∉ s := by
              rw [hjpos, FiniteCNFOARS.frame_succ] at hx
              exact Finset.disjoint_left.mp hdisj hx
            have hx_old : x ∈ C.frame ⟨i - 1, by omega⟩ :=
              C.strengthenFrame_frame_subset iPred cl.1 cl.2.2.1 cl.2.2.2 _ hx
            rcases hstep with rfl | htr
            · exact hx_s hy
            · exact hinv x (Finset.mem_sdiff.mpr ⟨hx_old, hx_s⟩) y hy htr }
    else
      have hnext : ∀ x ∈ C.frame fi \ s, ∀ y ∈ s, ¬M.step x y := by
        intro x hx y hy hstep
        exact hw ⟨x, Finset.mem_filter.mpr ⟨hx, y, hy, hstep⟩⟩
      finiteIndGenLoop cfg C s start hstart hstart_le hinit hpre (i + 1)
        (by omega) (by omega) (by simpa [fi] using hnext)
  else
    let iPred : Fin (k + 2) := ⟨k + 1, by omega⟩
    have hieq : i - 1 = k + 1 := by omega
    let cl := finiteGenerateClause cfg C s iPred hinit (fun x hx y hstep hy ↦
      hinv x (by simpa [hieq] using hx) y hy hstep)
    let C' := C.strengthenFrame iPred cl.1 cl.2.2.1 cl.2.2.2
    { next := C'
      lvl := k + 1
      hlvl_lo := by omega
      hlvl_hi := le_rfl
      hsub := fun j ↦ C.strengthenFrame_frame_subset iPred cl.1 cl.2.2.1 cl.2.2.2 j
      hblocked := fun j hj ↦
        Finset.disjoint_of_subset_left
          (C.strengthenFrame_posFrame_subset_cl iPred cl.1 cl.2.2.1 cl.2.2.2 j
            (by dsimp [iPred]; omega))
          cl.2.1.symm
      hconsec := fun hlt' ↦ by omega }
termination_by k + 2 - i

/-- Concrete `inductivelyGeneralize` (`fun:inductively_generalize`, `main.tex:883-898`). -/
private def finiteInductivelyGeneralize {M : FiniteTS S L}
    [DecidableRel M.step] (cfg : FinitePDRConfig M) {k : ℕ} (C : FiniteCNFOARS M k)
    (s : Finset S) (min : ℤ) (hmin_le : min ≤ (k + 1 : ℤ))
    (hreach : ∀ x ∈ s, ∃ y ∈ M.feared, M.lts.CanReach x y)
    (hpre_nonneg : 0 ≤ min →
      Disjoint M.init s ∧
      ∀ x ∈ C.frame ⟨min.toNat, by omega⟩, ∀ y ∈ s, ¬(x = y ∨ M.step x y)) :
    PLift M.ReachesFeared ⊕ IndGenOut C s (max 1 (min + 1).toNat) :=
  if hneg : min < 0 then
    let cands := M.init.filter (fun m₀ ↦ ∃ m₁ ∈ s, m₀ = m₁ ∨ M.step m₀ m₁)
    if hc : cands.Nonempty then
      Sum.inl ⟨by
        obtain ⟨m₀, hm₀⟩ := hc
        rcases Finset.mem_filter.mp hm₀ with ⟨hm₀_init, m₁, hm₁_s, hm₀₁⟩
        obtain ⟨y, hy, hreach_y⟩ := hreach m₁ hm₁_s
        refine ⟨m₀, hm₀_init, y, hy, ?_⟩
        rcases hm₀₁ with rfl | ⟨a, ha⟩
        · exact hreach_y
        · exact FiniteTS.canReach_trans M.lts (FiniteTS.canReach_single M.lts ha) hreach_y⟩
    else
      have h0 : ∀ x ∈ M.init, ∀ y ∈ s, ¬(x = y ∨ M.step x y) := by
        intro x hx y hy hxy
        exact hc ⟨x, Finset.mem_filter.mpr ⟨hx, y, hy, hxy⟩⟩
      have hinit : Disjoint M.init s := by
        rw [Finset.disjoint_left]
        intro x hx hxs
        exact h0 x hx x hxs (Or.inl rfl)
      have hmax : max 1 (min + 1).toNat = 1 := by omega
      have hinv : ∀ x ∈ C.frame ⟨0, by omega⟩ \ s, ∀ y ∈ s, ¬M.step x y := by
        intro x hx y hy hstep
        exact h0 x (Finset.mem_sdiff.mp hx).1 y hy (Or.inr hstep)
      Sum.inr (finiteIndGenLoop cfg C s (max 1 (min + 1).toNat) (by omega) (by omega)
        hinit (by simpa [hmax] using h0) (max 1 (min + 1).toNat) le_rfl (by omega)
        (by simpa [hmax] using hinv))
  else
    have hnn : 0 ≤ min := le_of_not_gt hneg
    have hstart : max 1 (min + 1).toNat = min.toNat + 1 := by omega
    have hstart_le : max 1 (min + 1).toNat ≤ k + 2 := by omega
    have hpre := hpre_nonneg hnn
    have hinv : ∀ x ∈ C.frame ⟨max 1 (min + 1).toNat - 1, by omega⟩ \ s,
        ∀ y ∈ s, ¬M.step x y := by
      intro x hx y hy hstep
      have heq : max 1 (min + 1).toNat - 1 = min.toNat := by omega
      have hx' : x ∈ C.frame ⟨min.toNat, by omega⟩ := by
        simpa [heq] using (Finset.mem_sdiff.mp hx).1
      exact hpre.2 x hx' y hy (Or.inr hstep)
    Sum.inr (finiteIndGenLoop cfg C s (max 1 (min + 1).toNat) (by omega) hstart_le
      hpre.1 (by simpa [hstart] using hpre.2) (max 1 (min + 1).toNat) le_rfl hstart_le hinv)

/-- Proof-obligation invariant maintained by `pushGeneralization` (`main.tex:900-920`). -/
private def PushInv {M : FiniteTS S L} {k : ℕ}
    (C : FiniteCNFOARS M k) (states : Finset (Finset S × ℕ)) : Prop :=
  ∀ p ∈ states,
    1 ≤ p.2 ∧ p.2 ≤ k + 2 ∧
    (∀ x ∈ p.1, ∃ y ∈ M.feared, M.lts.CanReach x y) ∧
    (p.2 = k + 2 → Disjoint (C.posFrame (Fin.last k)) p.1) ∧
    ∀ hp : p.2 ≤ k + 1,
      Disjoint M.init p.1 ∧
      Disjoint (C.frame ⟨p.2, by omega⟩) p.1 ∧
      ∀ x ∈ C.frame ⟨p.2 - 1, by omega⟩, ∀ y ∈ p.1, ¬(x = y ∨ M.step x y)

private theorem pushInv_of_sub {M : FiniteTS S L} {k : ℕ}
    {C C' : FiniteCNFOARS M k} {states : Finset (Finset S × ℕ)}
    (hinv : PushInv C states) (hsub : ∀ j : Fin (k + 2), C'.frame j ⊆ C.frame j) :
    PushInv C' states := by
  intro p hp
  rcases hinv p hp with ⟨h1, h2, hreach, htop, hle⟩
  refine ⟨h1, h2, hreach, fun heq ↦ Finset.disjoint_of_subset_left (hsub (Fin.last k).succ)
    (htop heq), fun hn ↦ ?_⟩
  rcases hle hn with ⟨hinit, hdisj, hconsec⟩
  exact ⟨hinit, Finset.disjoint_of_subset_left (hsub _) hdisj,
    fun x hx y hy hxy ↦ hconsec x (hsub _ hx) y hy hxy⟩

/-- Lexicographic termination measure `(totalF, E_potential, minTypeW)` for
`pushGeneralization`. -/
private def pushMeasure {M : FiniteTS S L} {k : ℕ}
    (C : FiniteCNFOARS M k) (states : Finset (Finset S × ℕ)) : ℕ × ℕ × ℕ :=
  let totalF := ∑ i : Fin (k + 1), (C.posFrame i).card
  let active := states.filter (fun p ↦ p.2 ≤ k + 1)
  let epot := ∑ p ∈ active,
    if h : p.2 < k + 1 then
      if ¬Disjoint (C.posFrame ⟨p.2, h⟩) p.1 then 0 else k + 2 - p.2
    else k + 2 - p.2
  let typeW := active.filter (fun p ↦
    ∃ h : p.2 < k + 1, ¬Disjoint (C.posFrame ⟨p.2, h⟩) p.1)
  let minW :=
    if hw : typeW.Nonempty then (typeW.image Prod.snd).min' (hw.image Prod.snd) else k + 2
  (totalF, epot, minW)

private theorem frames_eq_of_totalF_eq {M : FiniteTS S L} {k : ℕ}
    {C C' : FiniteCNFOARS M k} (hsub : ∀ j : Fin (k + 2), C'.frame j ⊆ C.frame j)
    (heq : (∑ j : Fin (k + 1), (C'.posFrame j).card) =
      ∑ j : Fin (k + 1), (C.posFrame j).card) :
    ∀ j : Fin (k + 1), C'.posFrame j = C.posFrame j := by
  intro j
  apply Finset.eq_of_subset_of_card_le (hsub j.succ)
  by_contra hlt
  have hlt' : (C'.posFrame j).card < (C.posFrame j).card := by
    change ¬(C.posFrame j).card ≤ (C'.posFrame j).card at hlt
    omega
  have hsum := Finset.sum_lt_sum (s := Finset.univ)
    (f := fun i : Fin (k + 1) ↦ (C'.posFrame i).card)
    (g := fun i : Fin (k + 1) ↦ (C.posFrame i).card)
    (fun i _ ↦ Finset.card_le_card (hsub i.succ))
    ⟨j, Finset.mem_univ j, hlt'⟩
  omega

/-- Concrete `pushGeneralization` (`proc:push_generalization`, `main.tex:900-920`). -/
private def finitePushGen {M : FiniteTS S L}
    [DecidableRel M.step] (cfg : FinitePDRConfig M) {k : ℕ} (C : FiniteCNFOARS M k)
    (states : Finset (Finset S × ℕ)) (hinv : PushInv C states) :
    PLift M.ReachesFeared ⊕
      { C' : FiniteCNFOARS M k //
        (∀ j : Fin (k + 2), C'.frame j ⊆ C.frame j) ∧
        ∀ p ∈ states, Disjoint (C'.posFrame (Fin.last k)) p.1 } :=
  let active := states.filter (fun p ↦ p.2 ≤ k + 1)
  if ha : active.Nonempty then
    let nMin := (active.image Prod.snd).min' (ha.image Prod.snd)
    let atMin := active.filter (fun p ↦ p.2 = nMin)
    have hAtMin : atMin.Nonempty := by
      obtain ⟨q, hq, hqn⟩ := Finset.mem_image.mp
        (Finset.min'_mem (active.image Prod.snd) (ha.image Prod.snd))
      exact ⟨q, Finset.mem_filter.mpr ⟨hq, hqn⟩⟩
    let chosen := cfg.pickObligation atMin hAtMin
    let s := chosen.1.1
    let n := chosen.1.2
    have hch_active : chosen.1 ∈ active := (Finset.mem_filter.mp chosen.2).1
    have hch_states : chosen.1 ∈ states := (Finset.mem_filter.mp hch_active).1
    have hn_le : n ≤ k + 1 := (Finset.mem_filter.mp hch_active).2
    have hn_min_eq : n = nMin := (Finset.mem_filter.mp chosen.2).2
    have hch_inv := hinv chosen.1 hch_states
    have hn_pos : 1 ≤ n := hch_inv.1
    have hreach_s := hch_inv.2.2.1
    have hpre_s := hch_inv.2.2.2.2 hn_le
    let pairs := (C.frame ⟨n, by omega⟩).product s |>.filter (fun mm' ↦ M.step mm'.1 mm'.2)
    if hp : pairs.Nonempty then
      let mm' := cfg.pickPair pairs hp
      let m := mm'.1.1
      let m' := mm'.1.2
      have hmm' := Finset.mem_filter.mp mm'.2
      have hm_frame : m ∈ C.frame ⟨n, by omega⟩ := (Finset.mem_product.mp hmm'.1).1
      have hm'_s : m' ∈ s := (Finset.mem_product.mp hmm'.1).2
      have hm_step : M.step m m' := hmm'.2
      let pG := cfg.generalizeWitness m s ⟨m', hm'_s, hm_step⟩
      let p := pG.1
      have hm_p : m ∈ p := pG.2.1
      have hp_step : ∀ x ∈ p, ∃ y ∈ s, M.step x y := pG.2.2
      have hreach_p : ∀ x ∈ p, ∃ y ∈ M.feared, M.lts.CanReach x y := by
        intro x hx
        obtain ⟨y, hy, ⟨a, ha⟩⟩ := hp_step x hx
        obtain ⟨z, hz, hreach_z⟩ := hreach_s y hy
        exact ⟨z, hz, FiniteTS.canReach_trans M.lts (FiniteTS.canReach_single M.lts ha) hreach_z⟩
      have hpre_p : 0 ≤ (n : ℤ) - 2 →
          Disjoint M.init p ∧
          ∀ x ∈ C.frame ⟨((n : ℤ) - 2).toNat, by omega⟩, ∀ y ∈ p, ¬(x = y ∨ M.step x y) := by
        intro hnn
        have hn2 : 2 ≤ n := by omega
        have hp_disj_prev : Disjoint (C.frame ⟨n - 1, by omega⟩) p := by
          rw [Finset.disjoint_left]
          intro x hx hxp
          obtain ⟨y, hy, hstep⟩ := hp_step x hxp
          exact hpre_s.2.2 x hx y hy (Or.inr hstep)
        have hinit_p : Disjoint M.init p :=
          Finset.disjoint_of_subset_left
            (C.frame_mono_le (Fin.zero_le ⟨n - 1, by omega⟩)) hp_disj_prev
        refine ⟨hinit_p, fun x hx y hy hxy ↦ ?_⟩
        have heq_idx : ((n : ℤ) - 2).toNat = n - 2 := by omega
        have hx' : x ∈ C.frame ⟨n - 2, by omega⟩ := by simpa [heq_idx] using hx
        rcases hxy with rfl | hstep
        · exact Finset.disjoint_left.mp hp_disj_prev
            (C.frame_mono_le (Fin.le_def.mpr (by simp; omega)) hx') hy
        · have hy_prev : y ∈ C.frame ⟨n - 1, by omega⟩ := by
            have hcon := C.frame_consec ⟨n - 2, by omega⟩ x hx' y hstep
            have hfin : (⟨n - 2, by omega⟩ : Fin (k + 1)).succ = ⟨n - 1, by omega⟩ :=
              Fin.ext (by simp; omega)
            rwa [hfin] at hcon
          exact Finset.disjoint_left.mp hp_disj_prev hy_prev hy
      match finiteInductivelyGeneralize cfg C p ((n : ℤ) - 2) (by omega) hreach_p hpre_p with
      | Sum.inl hcounter => Sum.inl hcounter
      | Sum.inr out =>
        let C' := out.next
        let l := out.lvl
        let states' := insert (p, l + 1) states
        have hinv' : PushInv C' states' := by
          intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hq
          · refine ⟨by omega, by have := out.hlvl_hi; omega, hreach_p, ?_, fun hl1 ↦ ?_⟩
            · intro hl_top
              have hl_eq : l = k + 1 := by omega
              exact out.hblocked (Fin.last k) (by dsimp [l] at hl_eq; simp [hl_eq])
            · have hl_lt : l < k + 1 := by omega
              have hfin : (⟨l + 1, by omega⟩ : Fin (k + 2)) =
                  (⟨l, hl_lt⟩ : Fin (k + 1)).succ := Fin.ext rfl
              have hdisj_p : Disjoint (C'.frame ⟨l + 1, by omega⟩) p := by
                rw [hfin, FiniteCNFOARS.frame_succ]
                exact out.hblocked ⟨l, hl_lt⟩ le_rfl
              have hinit_p : Disjoint M.init p :=
                Finset.disjoint_of_subset_left (C'.frame_mono_le (Fin.zero_le _)) hdisj_p
              exact ⟨hinit_p, hdisj_p, out.hconsec hl_lt⟩
          · exact pushInv_of_sub hinv out.hsub q hq
        have hm_posFrame : m ∈ C.posFrame ⟨n - 1, by omega⟩ := by
          have hfn : C.frame ⟨n, by omega⟩ = C.posFrame ⟨n - 1, by omega⟩ := by
            have hfin : (⟨n, by omega⟩ : Fin (k + 2)) = (⟨n - 1, by omega⟩ : Fin (k + 1)).succ :=
              Fin.ext (by simp; omega)
            rw [hfin, FiniteCNFOARS.frame_succ]
          exact hfn ▸ hm_frame
        have hmeas : Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))
            (pushMeasure C' states') (pushMeasure C states) := by
          by_cases hlt_F : (∑ j : Fin (k + 1), (C'.posFrame j).card) <
              ∑ j : Fin (k + 1), (C.posFrame j).card
          · exact Prod.Lex.left _ _ hlt_F
          · have hle_F : (∑ j : Fin (k + 1), (C'.posFrame j).card) ≤
                ∑ j : Fin (k + 1), (C.posFrame j).card :=
              Finset.sum_le_sum (fun j _ ↦ Finset.card_le_card (out.hsub j.succ))
            have heq_F : (∑ j : Fin (k + 1), (C'.posFrame j).card) =
                ∑ j : Fin (k + 1), (C.posFrame j).card := by omega
            have hframes_eq : ∀ j : Fin (k + 1), C'.posFrame j = C.posFrame j :=
              frames_eq_of_totalF_eq out.hsub heq_F
            have hl_lt_n1 : l < n - 1 := by
              by_contra hge
              have hge' : n - 1 ≤ l := by omega
              have hdisj := out.hblocked ⟨n - 1, by omega⟩ (by simp; omega)
              change Disjoint (C'.posFrame ⟨n - 1, _⟩) p at hdisj
              rw [hframes_eq] at hdisj
              exact Finset.disjoint_left.mp hdisj hm_posFrame hm_p
            have hl_eq : l + 1 = n - 1 := by
              have hlo := out.hlvl_lo
              have hstart_eq : max 1 (((n : ℤ) - 2) + 1).toNat = n - 1 := by omega
              omega
            have hnot_mem : (p, n - 1) ∉ active := by
              intro hmem
              have hge := Finset.min'_le (active.image Prod.snd) (n - 1)
                (Finset.mem_image.mpr ⟨(p, n - 1), hmem, rfl⟩)
              omega
            have htypeW_p : ∃ h : l + 1 < k + 1, ¬Disjoint (C'.posFrame ⟨l + 1, h⟩) p := by
              refine ⟨by omega, ?_⟩
              rw [hframes_eq]
              intro hdisj
              have hfin : (⟨l + 1, by omega⟩ : Fin (k + 1)) = ⟨n - 1, by omega⟩ :=
                Fin.ext (by simp [hl_eq])
              rw [hfin] at hdisj
              exact Finset.disjoint_left.mp hdisj hm_posFrame hm_p
            have hact' : states'.filter (fun q ↦ q.2 ≤ k + 1) =
                insert (p, l + 1) active := by
              ext q
              simp only [states', active, Finset.mem_filter, Finset.mem_insert]
              exact ⟨fun ⟨h, hle⟩ ↦ h.elim Or.inl (fun hq ↦ Or.inr ⟨hq, hle⟩),
                fun h ↦ h.elim (fun h1 ↦ ⟨Or.inl h1, by subst h1; omega⟩)
                  (fun ⟨hq, hle⟩ ↦ ⟨Or.inr hq, hle⟩)⟩
            have hepot_eq : (pushMeasure C' states').2.1 = (pushMeasure C states).2.1 := by
              dsimp only [pushMeasure]
              rw [hact', Finset.sum_insert (by simpa [hl_eq] using hnot_mem)]
              have hzero : (if h : (p, l + 1).2 < k + 1 then
                  if ¬Disjoint (C'.posFrame ⟨(p, l + 1).2, h⟩) (p, l + 1).1 then 0
                  else k + 2 - (p, l + 1).2 else k + 2 - (p, l + 1).2) = 0 := by
                simp [htypeW_p.1, htypeW_p.2]
              rw [hzero, zero_add]
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              by_cases hq : q.2 < k + 1 <;> simp only [hq, ↓reduceDIte, hframes_eq]
            have hminW_lt : (pushMeasure C' states').2.2 < (pushMeasure C states).2.2 := by
              dsimp only [pushMeasure]
              let typeW := active.filter (fun q ↦
                ∃ h : q.2 < k + 1, ¬Disjoint (C.posFrame ⟨q.2, h⟩) q.1)
              let typeW' := (states'.filter (fun q ↦ q.2 ≤ k + 1)).filter (fun q ↦
                ∃ h : q.2 < k + 1, ¬Disjoint (C'.posFrame ⟨q.2, h⟩) q.1)
              have htw' : typeW'.Nonempty :=
                ⟨(p, l + 1), Finset.mem_filter.mpr ⟨by rw [hact']; simp, htypeW_p⟩⟩
              have hmin'_eq : (typeW'.image Prod.snd).min' (htw'.image Prod.snd) = l + 1 := by
                refine le_antisymm (Finset.min'_le _ _ (Finset.mem_image.mpr
                  ⟨(p, l + 1), Finset.mem_filter.mpr ⟨by rw [hact']; simp, htypeW_p⟩, rfl⟩)) ?_
                apply Finset.le_min'
                intro y hy
                rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
                rw [Finset.mem_filter, hact', Finset.mem_insert] at hq
                rcases hq.1 with rfl | hq_act
                · exact le_rfl
                · have hge := Finset.min'_le (active.image Prod.snd) q.2
                    (Finset.mem_image.mpr ⟨q, hq_act, rfl⟩)
                  omega
              have htw'_if : (if hw : typeW'.Nonempty then
                  (typeW'.image Prod.snd).min' (hw.image Prod.snd) else k + 2) = l + 1 := by
                split_ifs; exact hmin'_eq
              rw [htw'_if]
              split_ifs with htw
              · rcases Finset.mem_image.mp
                  (Finset.min'_mem (typeW.image Prod.snd) (htw.image Prod.snd)) with ⟨q, hq, hq2⟩
                have hge := Finset.min'_le (active.image Prod.snd) q.2
                  (Finset.mem_image.mpr ⟨q, (Finset.mem_filter.mp hq).1, rfl⟩)
                rw [← hq2]; omega
              · omega
            rw [Prod.lex_def]; right; refine ⟨heq_F, ?_⟩
            rw [Prod.lex_def]; right; exact ⟨hepot_eq, hminW_lt⟩
        match finitePushGen cfg C' states' hinv' with
        | Sum.inl hcounter => Sum.inl hcounter
        | Sum.inr ⟨C'', hsub'', hdisj''⟩ =>
          Sum.inr ⟨C'', fun j ↦ (hsub'' j).trans (out.hsub j),
            fun q hq ↦ hdisj'' q (Finset.mem_insert_of_mem hq)⟩
    else
      have hunsat_n : ∀ x ∈ C.frame ⟨n, by omega⟩, ∀ y ∈ s, ¬(x = y ∨ M.step x y) := by
        intro x hx y hy hxy
        rcases hxy with rfl | hstep
        · exact Finset.disjoint_left.mp hpre_s.2.1 hx hy
        · exact hp ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hstep⟩⟩
      match finiteInductivelyGeneralize cfg C s (n : ℤ) (by omega) hreach_s
          (fun _ ↦ ⟨hpre_s.1, by simpa using hunsat_n⟩) with
      | Sum.inl hcounter => Sum.inl hcounter
      | Sum.inr out =>
        let C' := out.next
        let l := out.lvl
        let states' := insert (s, l + 1) (states.erase (s, n))
        have hstart_eq : max 1 ((n : ℤ) + 1).toNat = n + 1 := by omega
        have hl_ge : n ≤ l := by have := out.hlvl_lo; omega
        have hinv' : PushInv C' states' := by
          intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hq
          · refine ⟨by omega, by have := out.hlvl_hi; omega, hreach_s, ?_, fun hl1 ↦ ?_⟩
            · intro hl_top
              have hl_eq : l = k + 1 := by omega
              exact out.hblocked (Fin.last k) (by dsimp [l] at hl_eq; simp [hl_eq])
            · have hl_lt : l < k + 1 := by omega
              have hfin : (⟨l + 1, by omega⟩ : Fin (k + 2)) =
                  (⟨l, hl_lt⟩ : Fin (k + 1)).succ := Fin.ext rfl
              have hdisj_s : Disjoint (C'.frame ⟨l + 1, by omega⟩) s := by
                rw [hfin, FiniteCNFOARS.frame_succ]
                exact out.hblocked ⟨l, hl_lt⟩ le_rfl
              exact ⟨hpre_s.1, hdisj_s, out.hconsec hl_lt⟩
          · exact pushInv_of_sub hinv out.hsub q (Finset.mem_of_mem_erase hq)
        have hmeas : Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))
            (pushMeasure C' states') (pushMeasure C states) := by
          by_cases hlt_F : (∑ j : Fin (k + 1), (C'.posFrame j).card) <
              ∑ j : Fin (k + 1), (C.posFrame j).card
          · exact Prod.Lex.left _ _ hlt_F
          · have hle_F : (∑ j : Fin (k + 1), (C'.posFrame j).card) ≤
                ∑ j : Fin (k + 1), (C.posFrame j).card :=
              Finset.sum_le_sum (fun j _ ↦ Finset.card_le_card (out.hsub j.succ))
            have heq_F : (∑ j : Fin (k + 1), (C'.posFrame j).card) =
                ∑ j : Fin (k + 1), (C.posFrame j).card := by omega
            have hframes_eq : ∀ j : Fin (k + 1), C'.posFrame j = C.posFrame j :=
              frames_eq_of_totalF_eq out.hsub heq_F
            have hepot_lt : (pushMeasure C' states').2.1 < (pushMeasure C states).2.1 := by
              dsimp only [pushMeasure]
              let f : Finset S × ℕ → ℕ := fun p ↦
                if h : p.2 < k + 1 then
                  if ¬Disjoint (C.posFrame ⟨p.2, h⟩) p.1 then 0 else k + 2 - p.2
                else k + 2 - p.2
              let f' : Finset S × ℕ → ℕ := fun p ↦
                if h : p.2 < k + 1 then
                  if ¬Disjoint (C'.posFrame ⟨p.2, h⟩) p.1 then 0 else k + 2 - p.2
                else k + 2 - p.2
              have hf_eq : ∀ p, f' p = f p := fun p ↦ by
                dsimp only [f, f']
                by_cases h1 : p.2 < k + 1
                · simp only [h1, ↓reduceDIte, hframes_eq]
                · simp only [h1, ↓reduceDIte]
              have hchosen_typeE : f (s, n) = k + 2 - n := by
                dsimp only [f]
                by_cases hlt : n < k + 1
                · have hdisj : Disjoint (C.posFrame ⟨n, hlt⟩) s := by
                    have hblk := out.hblocked ⟨n, hlt⟩ (by dsimp [l] at hl_ge; exact hl_ge)
                    change Disjoint (C'.posFrame ⟨n, hlt⟩) s at hblk
                    rwa [hframes_eq] at hblk
                  simp [hlt, hdisj]
                · simp [hlt]
              let act' := states'.filter (fun p ↦ p.2 ≤ k + 1)
              have hsum_erase : (∑ p ∈ active, f p) = f (s, n) + ∑ p ∈ active.erase (s, n), f p :=
                (Finset.add_sum_erase active f hch_active).symm
              have hsum_act' : (∑ p ∈ act', f' p) = ∑ p ∈ act', f p :=
                Finset.sum_congr rfl (fun p _ ↦ hf_eq p)
              change (∑ p ∈ act', f' p) < ∑ p ∈ active, f p
              by_cases hl_top : l + 1 ≤ k + 1
              · have hact' : act' = insert (s, l + 1) (active.erase (s, n)) := by
                  ext q
                  simp only [act', states', active, Finset.mem_filter, Finset.mem_insert,
                    Finset.mem_erase]
                  exact ⟨fun ⟨h, hle⟩ ↦ h.elim Or.inl (fun ⟨hne, hq⟩ ↦ Or.inr ⟨hne, hq, hle⟩),
                    fun h ↦ h.elim (fun h1 ↦ ⟨Or.inl h1, h1 ▸ hl_top⟩)
                      (fun ⟨hne, hq, hle⟩ ↦ ⟨Or.inr ⟨hne, hq⟩, hle⟩)⟩
                rw [hsum_act', hact', hsum_erase]
                have hle_ins : (∑ p ∈ insert (s, l + 1) (active.erase (s, n)), f p) ≤
                    f (s, l + 1) + ∑ p ∈ active.erase (s, n), f p := by
                  by_cases hmem : (s, l + 1) ∈ active.erase (s, n)
                  · rw [Finset.insert_eq_of_mem hmem]; exact Nat.le_add_left _ _
                  · rw [Finset.sum_insert hmem]
                have hf_new_lt : f (s, l + 1) < f (s, n) := by
                  rw [hchosen_typeE]; dsimp only [f]; split_ifs <;> omega
                omega
              · have hact' : act' = active.erase (s, n) := by
                  ext q
                  simp only [act', states', active, Finset.mem_filter, Finset.mem_insert,
                    Finset.mem_erase]
                  exact ⟨fun ⟨h, hle⟩ ↦ h.elim
                      (fun h1 ↦ False.elim (hl_top (by subst h1; exact hle)))
                      (fun ⟨hne, hq⟩ ↦ ⟨hne, hq, hle⟩),
                    fun ⟨hne, hq, hle⟩ ↦ ⟨Or.inr ⟨hne, hq⟩, hle⟩⟩
                rw [hsum_act', hact', hsum_erase]; omega
            rw [Prod.lex_def]; right; refine ⟨heq_F, ?_⟩
            rw [Prod.lex_def]; exact Or.inl hepot_lt
        match finitePushGen cfg C' states' hinv' with
        | Sum.inl hcounter => Sum.inl hcounter
        | Sum.inr ⟨C'', hsub'', hdisj''⟩ =>
          Sum.inr ⟨C'', fun j ↦ (hsub'' j).trans (out.hsub j), by
            intro q hq
            by_cases hq_eq : q = (s, n)
            · subst hq_eq; exact hdisj'' (s, l + 1) (Finset.mem_insert_self _ _)
            · exact hdisj'' q (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hq_eq, hq⟩))⟩
  else
    Sum.inr ⟨C, fun _ ↦ Finset.Subset.rfl, fun p hp ↦ by
      have hp_eq : p.2 = k + 2 := by
        have hle := (hinv p hp).2.1
        by_contra hne
        exact ha ⟨p, Finset.mem_filter.mpr ⟨hp, by omega⟩⟩
      exact (hinv p hp).2.2.2.1 hp_eq⟩
termination_by pushMeasure C states
decreasing_by all_goals exact hmeas

/-- Concrete `strengthen` (`fun:strengthen`, `main.tex:803-828`). -/
private def finiteStrengthen {M : FiniteTS S L}
    [DecidableRel M.step] (cfg : FinitePDRConfig M) {k : ℕ} (C : FiniteCNFOARS M k)
    (hprev : ∀ hpos : 0 < k,
      ∀ x ∈ C.posFrame ⟨k - 1, by omega⟩, ∀ y ∈ M.feared, ¬M.step x y) :
    PLift M.ReachesFeared ⊕
      { C' : FiniteCNFOARS M k //
        (∀ j : Fin (k + 2), C'.frame j ⊆ C.frame j) ∧
        ∀ x ∈ C'.posFrame (Fin.last k), ∀ y, M.step x y → y ∉ M.feared } :=
  let witnesses := (C.posFrame (Fin.last k)).product M.feared |>.filter
    (fun mm' ↦ M.step mm'.1 mm'.2)
  if hw : witnesses.Nonempty then
    let mm' := cfg.pickPair witnesses hw
    let m := mm'.1.1; let m' := mm'.1.2
    have hmm' := Finset.mem_filter.mp mm'.2
    have hm_frame : m ∈ C.posFrame (Fin.last k) := (Finset.mem_product.mp hmm'.1).1
    have hm'_feared : m' ∈ M.feared := (Finset.mem_product.mp hmm'.1).2
    have hm_step : M.step m m' := hmm'.2
    let sG := cfg.generalizeWitness m M.feared ⟨m', hm'_feared, hm_step⟩
    let s := sG.1
    have hm_s : m ∈ s := sG.2.1
    have hs_step : ∀ x ∈ s, ∃ y ∈ M.feared, M.step x y := sG.2.2
    have hreach_s : ∀ x ∈ s, ∃ y ∈ M.feared, M.lts.CanReach x y := fun x hx ↦ by
      obtain ⟨y, hy, ⟨a, ha⟩⟩ := hs_step x hx
      exact ⟨y, hy, FiniteTS.canReach_single M.lts ha⟩
    have hpre_s : 0 ≤ (k + 1 : ℤ) - 2 →
        Disjoint M.init s ∧
        ∀ x ∈ C.frame ⟨((k + 1 : ℤ) - 2).toNat, by omega⟩, ∀ y ∈ s, ¬(x = y ∨ M.step x y) := by
      intro hnn
      have hkpos : 0 < k := by omega
      have hdisj_k : Disjoint (C.posFrame ⟨k - 1, by omega⟩) s := by
        rw [Finset.disjoint_left]
        intro x hx hxs
        obtain ⟨y, hy, hstep⟩ := hs_step x hxs
        exact hprev hkpos x hx y hy hstep
      have hinit_s : Disjoint M.init s :=
        Finset.disjoint_of_subset_left
          (C.frame_mono_le (Fin.zero_le (⟨k - 1, by omega⟩ : Fin (k + 1)).succ)) hdisj_k
      refine ⟨hinit_s, fun x hx y hy hxy ↦ ?_⟩
      have heq_idx : ((k + 1 : ℤ) - 2).toNat = k - 1 := by omega
      have hx' : x ∈ C.frame ⟨k - 1, by omega⟩ := by simpa [heq_idx] using hx
      have hle_k : (⟨k - 1, by omega⟩ : Fin (k + 2)) ≤ (⟨k - 1, by omega⟩ : Fin (k + 1)).succ :=
        Fin.le_def.mpr (by simp)
      rcases hxy with rfl | hstep
      · exact Finset.disjoint_left.mp hdisj_k (C.frame_mono_le hle_k hx') hy
      · exact Finset.disjoint_left.mp hdisj_k (C.frame_consec ⟨k - 1, by omega⟩ x hx' y hstep) hy
    match finiteInductivelyGeneralize cfg C s ((k + 1 : ℤ) - 2) (by omega) hreach_s hpre_s with
    | Sum.inl hcounter => Sum.inl hcounter
    | Sum.inr out =>
      let C₁ := out.next; let n := out.lvl
      have hpush_inv : PushInv C₁ {(s, n + 1)} := by
        intro q hq; rw [Finset.mem_singleton.mp hq]
        refine ⟨by omega, by have := out.hlvl_hi; omega, hreach_s, ?_, fun hn1 ↦ ?_⟩
        · intro hn_top
          have hn_eq : n = k + 1 := by omega
          exact out.hblocked (Fin.last k) (by dsimp [n] at hn_eq; simp [hn_eq])
        · have hn_lt : n < k + 1 := by omega
          have hfin : (⟨n + 1, by omega⟩ : Fin (k + 2)) =
              (⟨n, hn_lt⟩ : Fin (k + 1)).succ := Fin.ext rfl
          have hdisj_s : Disjoint (C₁.frame ⟨n + 1, by omega⟩) s := by
            rw [hfin, FiniteCNFOARS.frame_succ]; exact out.hblocked ⟨n, hn_lt⟩ le_rfl
          have hinit_s : Disjoint M.init s :=
            Finset.disjoint_of_subset_left (C₁.frame_mono_le (Fin.zero_le _)) hdisj_s
          exact ⟨hinit_s, hdisj_s, out.hconsec hn_lt⟩
      match finitePushGen cfg C₁ {(s, n + 1)} hpush_inv with
      | Sum.inl hcounter => Sum.inl hcounter
      | Sum.inr ⟨C₂, hsub₂, hdisj₂⟩ =>
        have hsub_all : ∀ j : Fin (k + 2), C₂.frame j ⊆ C.frame j :=
          fun j ↦ (hsub₂ j).trans (out.hsub j)
        have hm_not_C₂ : m ∉ C₂.posFrame (Fin.last k) :=
          Finset.disjoint_right.mp (hdisj₂ (s, n + 1) (Finset.mem_singleton_self _)) hm_s
        have hcard : (C₂.posFrame (Fin.last k)).card < (C.posFrame (Fin.last k)).card :=
          Finset.card_lt_card
            ((Finset.ssubset_iff_of_subset (hsub_all (Fin.last k).succ)).mpr
              ⟨m, hm_frame, hm_not_C₂⟩)
        have hprev₂ : ∀ hpos : 0 < k,
            ∀ x ∈ C₂.posFrame ⟨k - 1, by omega⟩, ∀ y ∈ M.feared, ¬M.step x y :=
          fun hpos x hx y hy hstep ↦
            hprev hpos x (hsub_all (⟨k - 1, by omega⟩ : Fin (k + 1)).succ hx) y hy hstep
        match finiteStrengthen cfg C₂ hprev₂ with
        | Sum.inl hcounter => Sum.inl hcounter
        | Sum.inr ⟨C₃, hsub₃, hstrong₃⟩ =>
          Sum.inr ⟨C₃, fun j ↦ (hsub₃ j).trans (hsub_all j), hstrong₃⟩
  else
    Sum.inr ⟨C, fun _ ↦ Finset.Subset.rfl, fun x hx y hstep hy ↦
      hw ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hstep⟩⟩⟩
termination_by (C.posFrame (Fin.last k)).card

/-- Single outer-loop round of `prove`: `strengthen`, `extendFrame`, `propagateClauses`, and
syntactic convergence check `CL(Fᵢ) = CL(F_{i+1})`. -/
private def finitePDRStep {M : FiniteTS S L}
    [DecidableRel M.step] (cfg : FinitePDRConfig M) (k : ℕ) (hk : k ≤ Fintype.card S)
    (C : FiniteCNFOARS M k)
    (hprev : ∀ hpos : 0 < k, ∀ x ∈ C.posFrame ⟨k - 1, by omega⟩, ∀ y ∈ M.feared, ¬M.step x y) :
    { res : FinitePDRResult S //
      (∀ R, res = .proved R → M.IsCertificateOfInvariance R ∧ M.IsInvariant) ∧
      (res = .refuted → M.ReachesFeared) } ⊕
    { C' : FiniteCNFOARS M (k + 1) //
      k < Fintype.card S ∧
      ∀ hpos : 0 < k + 1,
        ∀ x ∈ C'.posFrame ⟨(k + 1) - 1, by omega⟩, ∀ y ∈ M.feared, ¬M.step x y } :=
  match finiteStrengthen cfg C hprev with
  | Sum.inl hreach =>
    Sum.inl ⟨.refuted, ⟨fun _ h ↦ False.elim (by cases h), fun _ ↦ hreach.down⟩⟩
  | Sum.inr ⟨C₁, _, hstrong⟩ =>
    let Cext := C₁.extendFrame hstrong
    let C₂ := Cext.propagateClauses
    if heq : ∃ i : Fin (k + 1), C₂.clauses i.castSucc = C₂.clauses i.succ then
      let cands := (Finset.univ : Finset (Fin (k + 1))).filter
        (fun i ↦ C₂.clauses i.castSucc = C₂.clauses i.succ)
      have hcands : cands.Nonempty := by
        obtain ⟨i, hi⟩ := heq
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      let iFin : Fin (k + 1) := cands.min' hcands
      have hiFin : C₂.clauses iFin.castSucc = C₂.clauses iFin.succ :=
        (Finset.mem_filter.mp (Finset.min'_mem cands hcands)).2
      Sum.inl ⟨.proved (C₂.posFrame iFin.castSucc),
        ⟨fun R hR ↦ by cases hR; exact C₂.certificate_of_clauses_eq iFin hiFin,
         fun h ↦ False.elim (by cases h)⟩⟩
    else
      have hk_lt : k < Fintype.card S := by
        by_contra hge
        have hk_eq : k = Fintype.card S := by omega
        subst hk_eq
        have hstab : ∃ i : Fin (Fintype.card S + 1),
            (C₂.posFrame i.castSucc : Set S) = (C₂.posFrame i.succ : Set S) := by
          apply finite_frame_chain_stabilizes Finset.univ
            (fun i ↦ (C₂.posFrame i : Set S))
          · intro i x _; exact Finset.mem_coe.mpr (Finset.mem_univ x)
          · intro i; exact Finset.coe_subset.mpr (C₂.frame_mono i.succ)
        obtain ⟨i, hi⟩ := hstab
        have hi_finset : C₂.posFrame i.castSucc = C₂.posFrame i.succ := by
          ext x; exact Set.ext_iff.mp hi x
        exact heq ⟨i, Cext.propagateClauses_clauses_eq_of_frame_eq i hi_finset⟩
      have hprev₂ : ∀ hpos : 0 < k + 1,
          ∀ x ∈ C₂.posFrame ⟨(k + 1) - 1, by omega⟩, ∀ y ∈ M.feared, ¬M.step x y := by
        intro _ x hx y hy hstep
        have hdisj : Disjoint (C₂.posFrame ⟨k + 1, by omega⟩) M.feared :=
          C₂.posFrame_safe ⟨k + 1, by omega⟩
        exact Finset.disjoint_left.mp hdisj (C₂.consec (Fin.last k) x hx y hstep) hy
      Sum.inr ⟨C₂, hk_lt, hprev₂⟩

/-- Main iteration of `prove` (`fun:prove`, `main.tex:771-778`). -/
private def finitePDRLoop {M : FiniteTS S L}
    [DecidableRel M.step] (cfg : FinitePDRConfig M) :
    (k : ℕ) → k ≤ Fintype.card S → (C : FiniteCNFOARS M k) →
    (∀ hpos : 0 < k, ∀ x ∈ C.posFrame ⟨k - 1, by omega⟩, ∀ y ∈ M.feared, ¬M.step x y) →
    { res : FinitePDRResult S //
      (∀ R, res = .proved R → M.IsCertificateOfInvariance R ∧ M.IsInvariant) ∧
      (res = .refuted → M.ReachesFeared) }
  | k, hk, C, hprev =>
    match finitePDRStep cfg k hk C hprev with
    | Sum.inl done => done
    | Sum.inr ⟨C₂, hk_lt, hprev₂⟩ => finitePDRLoop cfg (k + 1) hk_lt C₂ hprev₂
termination_by k _ _ _ => Fintype.card S - k

/-- **Concrete Deterministic PDR Algorithm for Finite Transition Systems** (`fun:prove`,
`main.tex:757-920`, `960-962`). Always terminates and returns either `.proved R` with an inductive
invariant certificate `R`, or `.refuted` when `M.feared` is reachable from `M.init`. -/
def finitePDRProve {M : FiniteTS S L} [DecidableRel M.step]
    (cfg : FinitePDRConfig M) : FinitePDRResult S :=
  if h0 : Disjoint M.init M.feared ∧ ∀ x ∈ M.init, ∀ y, M.step x y → y ∉ M.feared then
    let C₀ := FiniteCNFOARS.initOARS M h0.1 h0.2
    (finitePDRLoop cfg 0 (Nat.zero_le _) C₀ (fun h ↦ by omega)).1
  else
    .refuted

/-- Soundness of `finitePDRProve` (invariant case): returning `.proved R` yields a Certificate of
Invariance `R` and proves `M.IsInvariant`. -/
theorem finitePDRProve_sound_proved {M : FiniteTS S L} [DecidableRel M.step]
    (cfg : FinitePDRConfig M) {R : Finset S}
    (hproved : finitePDRProve cfg = .proved R) :
    M.IsCertificateOfInvariance R ∧ M.IsInvariant := by
  unfold finitePDRProve at hproved
  split_ifs at hproved with h0
  exact (finitePDRLoop cfg 0 (Nat.zero_le _)
    (FiniteCNFOARS.initOARS M h0.1 h0.2) (fun h ↦ by omega)).2.1 R hproved

/-- Soundness of `finitePDRProve` (counterexample case): returning `.refuted` implies `M.feared`
is reachable from `M.init`. -/
theorem finitePDRProve_sound_refuted {M : FiniteTS S L} [DecidableRel M.step]
    (cfg : FinitePDRConfig M) (hrefuted : finitePDRProve cfg = .refuted) :
    M.ReachesFeared := by
  unfold finitePDRProve at hrefuted
  split_ifs at hrefuted with h0
  · exact (finitePDRLoop cfg 0 (Nat.zero_le _)
      (FiniteCNFOARS.initOARS M h0.1 h0.2) (fun h ↦ by omega)).2.2 hrefuted
  · push Not at h0
    by_cases hdisj : Disjoint M.init M.feared
    · obtain ⟨x, hx, y, ⟨a, ha⟩, hy⟩ := h0 hdisj
      exact ⟨x, hx, y, hy, FiniteTS.canReach_single M.lts ha⟩
    · rw [Finset.disjoint_left] at hdisj
      push Not at hdisj
      obtain ⟨x, hx, hfx⟩ := hdisj
      exact ⟨x, hx, x, hfx, Cslib.LTS.CanReach.refl M.lts x⟩

/-- **Completeness and Termination of Concrete Deterministic PDR on Finite Transition Systems**
(`main.tex:960-962`): `finitePDRProve` always terminates and decides `M.IsInvariant` (returning
`.proved R` iff `M.IsInvariant`, and `.refuted` iff `M.ReachesFeared`). -/
theorem finitePDRProve_complete_iff {M : FiniteTS S L} [DecidableRel M.step]
    (cfg : FinitePDRConfig M) :
    ((∃ R : Finset S, finitePDRProve cfg = .proved R) ↔ M.IsInvariant) ∧
    (finitePDRProve cfg = .refuted ↔ M.ReachesFeared) := by
  have hdisj_iff : (∃ R : Finset S, finitePDRProve cfg = .proved R) ↔
      finitePDRProve cfg ≠ .refuted := by cases h : finitePDRProve cfg <;> simp
  have href : finitePDRProve cfg = .refuted ↔ M.ReachesFeared := by
    refine ⟨finitePDRProve_sound_refuted cfg, fun hreach ↦ by_contra fun hne ↦ ?_⟩
    obtain ⟨R, hR⟩ := hdisj_iff.mpr hne
    exact (M.isInvariant_iff_not_reachesFeared.mp (finitePDRProve_sound_proved cfg hR).2) hreach
  rw [hdisj_iff, M.isInvariant_iff_not_reachesFeared]
  exact ⟨not_congr href, href⟩

end FinitePDR

/-! ### Petri Nets Restricted to a Finite Closed Marking Domain (`main.tex:380-383`, `960-962`) -/

section PetriNetFiniteBridge

variable {P : Type u} {T : Type v}

/-- Restrict a marked Petri net `(N, m₀)` and feared predicate `𝔽` to a finite closed set of
markings `S : Finset (Marking P)`, yielding a `FiniteTS`. -/
noncomputable def MarkedPetriNet.toFiniteTS (M : MarkedPetriNet P T) (S : Finset (Marking P))
    (hinit : M.init ∈ S) (_hclosed : ∀ m ∈ S, ∀ t m', M.net.Fires m t m' → m' ∈ S)
    (fearedPred : LIAFormula P) :
    FiniteTS { m : Marking P // m ∈ S } T where
  lts := { Tr := fun x t y ↦ M.net.Fires x.1 t y.1 }
  init := {⟨M.init, hinit⟩}
  feared := by
    classical
    exact Finset.univ.filter (fun x : { m : Marking P // m ∈ S } ↦ fearedPred.models x.1)

/-- Transition relation of `MarkedPetriNet.toFiniteTS`. -/
theorem MarkedPetriNet.toFiniteTS_tr (M : MarkedPetriNet P T) (S : Finset (Marking P))
    (hinit : M.init ∈ S) (hclosed : ∀ m ∈ S, ∀ t m', M.net.Fires m t m' → m' ∈ S)
    (fearedPred : LIAFormula P) (x : { m : Marking P // m ∈ S }) (t : T)
    (y : { m : Marking P // m ∈ S }) :
    (M.toFiniteTS S hinit hclosed fearedPred).lts.Tr x t y ↔ M.net.Fires x.1 t y.1 := by rfl

/-- Unlabelled step relation of `MarkedPetriNet.toFiniteTS`. -/
theorem MarkedPetriNet.toFiniteTS_step (M : MarkedPetriNet P T) (S : Finset (Marking P))
    (hinit : M.init ∈ S) (hclosed : ∀ m ∈ S, ∀ t m', M.net.Fires m t m' → m' ∈ S)
    (fearedPred : LIAFormula P) (x y : { m : Marking P // m ∈ S }) :
    (M.toFiniteTS S hinit hclosed fearedPred).step x y ↔
      ∃ t : T, M.net.Fires x.1 t y.1 := by rfl

/-- Initial state set of `MarkedPetriNet.toFiniteTS`. -/
theorem MarkedPetriNet.toFiniteTS_init (M : MarkedPetriNet P T) (S : Finset (Marking P))
    (hinit : M.init ∈ S) (hclosed : ∀ m ∈ S, ∀ t m', M.net.Fires m t m' → m' ∈ S)
    (fearedPred : LIAFormula P) :
    (M.toFiniteTS S hinit hclosed fearedPred).init = {⟨M.init, hinit⟩} := by rfl

/-- Feared state membership of `MarkedPetriNet.toFiniteTS`. -/
theorem MarkedPetriNet.toFiniteTS_feared (M : MarkedPetriNet P T) (S : Finset (Marking P))
    (hinit : M.init ∈ S) (hclosed : ∀ m ∈ S, ∀ t m', M.net.Fires m t m' → m' ∈ S)
    (fearedPred : LIAFormula P) (x : { m : Marking P // m ∈ S }) :
    x ∈ (M.toFiniteTS S hinit hclosed fearedPred).feared ↔ fearedPred.models x.1 := by
  classical
  simp [MarkedPetriNet.toFiniteTS]

theorem MarkedPetriNet.toFiniteTS_canReach_iff (M : MarkedPetriNet P T) (S : Finset (Marking P))
    (hinit : M.init ∈ S) (hclosed : ∀ m ∈ S, ∀ t m', M.net.Fires m t m' → m' ∈ S)
    (fearedPred : LIAFormula P) (x : { m : Marking P // m ∈ S }) (m : Marking P) :
    (∃ y : { m : Marking P // m ∈ S },
      (M.toFiniteTS S hinit hclosed fearedPred).lts.CanReach x y ∧ y.1 = m) ↔
      M.net.Reachable x.1 m := by
  constructor
  · rintro ⟨y, ⟨σ, hσ⟩, rfl⟩
    refine ⟨σ, ?_⟩
    induction hσ with
    | refl => exact Cslib.LTS.MTr.refl
    | @stepL a t b τ c htr _ ih =>
      exact Cslib.LTS.MTr.stepL ((M.net.toLTS_tr a.1 t b.1).mpr htr) ih
  · rintro ⟨σ, hσ⟩
    induction σ generalizing x m with
    | nil =>
      have heq := Cslib.LTS.MTr.nil_eq M.net.toLTS hσ
      subst heq; exact ⟨x, Cslib.LTS.CanReach.refl _ x, rfl⟩
    | cons t τ ih =>
      cases hσ with
      | @stepL _ _ m₁ _ _ htr hrest =>
        have hfires : M.net.Fires x.1 t m₁ := (M.net.toLTS_tr x.1 t m₁).mp htr
        have hm₁ : m₁ ∈ S := hclosed x.1 x.2 t m₁ hfires
        obtain ⟨y, ⟨τ', hτ'⟩, hy⟩ := ih ⟨m₁, hm₁⟩ m hrest
        have htr' : (M.toFiniteTS S hinit hclosed fearedPred).lts.Tr x t ⟨m₁, hm₁⟩ := hfires
        exact ⟨y, ⟨t :: τ', Cslib.LTS.MTr.stepL htr' hτ'⟩, hy⟩

theorem MarkedPetriNet.toFiniteTS_isInvariant_iff (M : MarkedPetriNet P T)
    (S : Finset (Marking P)) (hinit : M.init ∈ S)
    (hclosed : ∀ m ∈ S, ∀ t m', M.net.Fires m t m' → m' ∈ S)
    (fearedPred : LIAFormula P) :
    (M.toFiniteTS S hinit hclosed fearedPred).IsInvariant ↔
      IsInvariant M fearedPred.not := by
  constructor
  · rw [isInvariant_iff]; intro hinv m hm
    rw [BoundedLIAFormula.models_not]; intro hF
    rw [MarkedPetriNet.mem_reachableSet_iff] at hm
    obtain ⟨y, hreach, rfl⟩ :=
      (M.toFiniteTS_canReach_iff S hinit hclosed fearedPred ⟨M.init, hinit⟩ m).mpr hm
    exact hinv ⟨M.init, hinit⟩ (Finset.mem_singleton_self _) y hreach
      ((M.toFiniteTS_feared S hinit hclosed fearedPred y).mpr hF)
  · intro hinv s₀ hs₀ s hreach hmem
    rw [isInvariant_iff] at hinv; rw [Finset.mem_singleton.mp hs₀] at hreach
    have hm : M.net.Reachable M.init s.1 :=
      (M.toFiniteTS_canReach_iff S hinit hclosed fearedPred ⟨M.init, hinit⟩ s.1).mp
        ⟨s, hreach, rfl⟩
    have hnot := hinv s.1 ((M.mem_reachableSet_iff s.1).mpr hm)
    exact (BoundedLIAFormula.models_not _ _).mp hnot
      ((M.toFiniteTS_feared S hinit hclosed fearedPred s).mp hmem)

/-- **Completeness and Termination of Concrete Deterministic PDR for Finite-Domain Petri Nets**
(`main.tex:960-962`): for any marked Petri net `(N, m₀)` closed under a finite marking set `S`,
`finitePDRProve` terminates and decides `IsInvariant M (¬𝔽)`. -/
theorem petriNet_finiteDomain_pdr_complete [DecidableEq (Marking P)]
    (M : MarkedPetriNet P T) (S : Finset (Marking P))
    (hinit : M.init ∈ S) (hclosed : ∀ m ∈ S, ∀ t m', M.net.Fires m t m' → m' ∈ S)
    (fearedPred : LIAFormula P)
    [DecidableRel (M.toFiniteTS S hinit hclosed fearedPred).step]
    (cfg : FinitePDRConfig (M.toFiniteTS S hinit hclosed fearedPred)) :
    ((∃ R, finitePDRProve cfg = .proved R) ↔ IsInvariant M fearedPred.not) ∧
    (finitePDRProve cfg = .refuted ↔ ∃ m ∈ M.reachableSet, fearedPred.models m) := by
  have hcomp := finitePDRProve_complete_iff cfg
  have hinv_iff := M.toFiniteTS_isInvariant_iff S hinit hclosed fearedPred
  refine ⟨hcomp.1.trans hinv_iff, ?_⟩
  rw [hcomp.2, ← not_iff_not, (FiniteTS.isInvariant_iff_not_reachesFeared _).symm, hinv_iff]
  simp [isInvariant_iff, BoundedLIAFormula.models_not]

end PetriNetFiniteBridge

/-! ### Finite-State PDR Non-Vacuity Witness -/

/-- Joint non-degenerate finite-state witness demonstrating `finitePDRProve` terminating with an
inductive invariant on a 4-state, 2-label transition system with a 3-state cycle and an unreachable
feared sink state. -/
theorem finitePDR_joint_nonvacuity :
    ∃ (M : FiniteTS (Fin 4) (Fin 2)) (R : Finset (Fin 4)),
      let : DecidableRel M.step := Classical.decRel _
      finitePDRProve (FinitePDRConfig.classical M) = .proved R ∧
      M.IsCertificateOfInvariance R ∧
      M.IsInvariant := by
  let lts : Cslib.LTS (Fin 4) (Fin 2) :=
    { Tr := fun x l y ↦
        (l = 0 ∧ ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 0))) ∨
        (l = 1 ∧ x = 3 ∧ y = 3) }
  let M : FiniteTS (Fin 4) (Fin 2) := { lts := lts, init := {0}, feared := {3} }
  let : DecidableRel M.step := Classical.decRel _
  have hcert0 : M.IsCertificateOfInvariance {0, 1, 2} := by
    refine ⟨by simp [M], fun x hx y ⟨l, hl⟩ ↦ ?_, by simp [M]⟩
    rcases hl with ⟨_, htr⟩ | ⟨_, rfl, rfl⟩
    · rcases htr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · simp at hx
  obtain ⟨R, hR⟩ := (finitePDRProve_complete_iff (FinitePDRConfig.classical M)).1.mpr
    (M.certificate_of_invariance hcert0)
  have hsound := finitePDRProve_sound_proved (FinitePDRConfig.classical M) hR
  exact ⟨M, R, hR, hsound.1, hsound.2⟩

end Papers.arxiv_2208_03043
