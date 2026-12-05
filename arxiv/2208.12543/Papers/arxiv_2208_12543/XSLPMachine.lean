module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans L. Bodlaender, Carla Groenland, Michał
   Pilipczuk, "Parameterized Complexity of Binary CSP: Vertex Cover, Treedepth, and Related
   Parameters", arXiv:2208.12543, https://arxiv.org/abs/2208.12543. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12543.XSLPMachineBlockGenSpace2
public import Papers.arxiv_2208_12543.XSLPMachineFwd
public import Papers.arxiv_2208_12543.XSLPMachineRed
public import Papers.arxiv_2208_12543.XSLPMachineReg

/-!
# Machine Characterization of `XSLP` (Theorem `thm:machine-characterization`)

Combines the three directions of Section 4.1 (`arXiv:2208.12543`, lines 494–725):
1. `xslp_imp_decidedByXSLPAROSM`: `A ∈ XSLP enc κ → DecidedByXSLPAROSM enc κ A`;
2. `exists_regular_AROSM` (Lemma 9 / `lem:regularization`): every XSLP-bounded AROSM can be
   regularized into an equivalent regular AROSM;
3. `mem_XSLP_of_regularAROSM` (Lemma `lem:regular-reduction`): every regular AROSM deciding
   `(A, κ)` reduces to `BinCSPTD` in `PL`, placing `(A, κ)` in `XSLP`.
-/

namespace Papers.arxiv_2208_12543

open Cslib.Complexity Turing.MultiTapeTM

/-- **Theorem `thm:machine-characterization`** (`arXiv:2208.12543`, Theorem 8, lines 494–502):
for any parameterized problem `(A, κ)` with logspace-computable parameterization `κ`, membership
in `XSLP` is equivalent to decidability by a finite-state alternating read-once stack machine
(AROSM) within the XSLP resource bounds, and also to decidability by a regular AROSM. -/
public theorem thm_machine_characterization {α : Type} {enc : α ↪ List Bool} {κ : α → ℕ}
    {A : Set α} (hκ : ComputableInLogSpace κ enc encNat) :
    (A ∈ XSLP enc κ ↔ DecidedByXSLPAROSM enc κ A) ∧
    (DecidedByXSLPAROSM enc κ A ↔
      ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : AROSM k State),
        IsRegularAROSM M enc κ A) := by
  have h12 : A ∈ XSLP enc κ → DecidedByXSLPAROSM enc κ A := xslp_imp_decidedByXSLPAROSM
  have h23 : DecidedByXSLPAROSM enc κ A →
      ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : AROSM k State),
        IsRegularAROSM M enc κ A := by
    rintro ⟨k, State, hfin, M, hM⟩
    exact exists_regular_AROSM M hκ hM
  have h31 : (∃ (k : ℕ) (State : Type) (_ : Finite State) (M : AROSM k State),
        IsRegularAROSM M enc κ A) → A ∈ XSLP enc κ := by
    rintro ⟨k, State, hfin, M, hreg⟩
    exact mem_XSLP_of_regularAROSM M hκ hreg
  have h32 : (∃ (k : ℕ) (State : Type) (_ : Finite State) (M : AROSM k State),
        IsRegularAROSM M enc κ A) → DecidedByXSLPAROSM enc κ A := by
    rintro ⟨k, State, hfin, M, hreg⟩
    exact ⟨k, State, hfin, M, hreg.decidesInXSLPBounds⟩
  exact ⟨⟨h12, fun h2 => h31 (h23 h2)⟩, ⟨h23, h32⟩⟩

/-- Zero-side-hypothesis specialization of **Theorem `thm:machine-characterization`** to
parameterized languages `A : Set (List Bool × ℕ)` with canonical encoding `encPair encBits encNat`
and parameter `Prod.snd`. -/
public theorem thm_machine_characterization_lang (A : Set (List Bool × ℕ)) :
    (A ∈ XSLP (encPair encBits encNat) Prod.snd ↔
      DecidedByXSLPAROSM (encPair encBits encNat) Prod.snd A) ∧
    (DecidedByXSLPAROSM (encPair encBits encNat) Prod.snd A ↔
      ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : AROSM k State),
        IsRegularAROSM M (encPair encBits encNat) Prod.snd A) :=
  thm_machine_characterization (ComputableInLogSpace.snd encBits encNat)

end Papers.arxiv_2208_12543
