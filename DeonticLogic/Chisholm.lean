/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import DeonticLogic.Dyadic
public import Mathlib.Data.Fintype.Prod

/-!
# Chisholm's paradox

Chisholm's four sentences appear consistent and independent of one another:

1. it ought to be that Jones goes to help his neighbours;
2. it ought to be that if he goes, he tells them he is coming;
3. if he does not go, he ought not to tell them he is coming;
4. he does not go.

Read in monadic deontic logic, with 2 as an obligation of a conditional and 3 as a conditional
with an obligation as its consequent, they are inconsistent on serial frames. Dyadic obligation
gives 2 and 3 the same form and has a model of all four.
-/

@[expose] public section

namespace DeonticLogic.Chisholm

open ModalLogic

/-- The monadic reading of Chisholm's sentences is inconsistent on serial frames. -/
theorem monadic_inconsistent {World : Type*} {ideal : Frame World} (hs : ideal.Serial) (w : World)
    (go tell : World → Prop) :
    ¬ (Ought ideal w go ∧ Ought ideal w (fun v => go v → tell v) ∧
      (¬ go w → Ought ideal w fun v => ¬ tell v) ∧ ¬ go w) := by
  rintro ⟨h₁, h₂, h₃, h₄⟩
  obtain ⟨v, hv⟩ := hs w
  exact h₃ h₄ v hv (h₂ v hv (h₁ v hv))

/-- A world records whether Jones goes and whether he tells. -/
abbrev World := Bool × Bool

/-- The worlds at which Jones goes. -/
def go : Set World := {v | v.1 = true}

/-- The worlds at which Jones tells his neighbours that he is coming. -/
def tell : Set World := {v | v.2 = true}

/-- Going and telling is best. Next is doing neither, then telling without going, and last going
without telling. -/
def rank : World → ℕ
  | (true, true) => 0
  | (false, false) => 1
  | (false, true) => 2
  | (true, false) => 3

/-- The ideality standard of the model. -/
def standard : Ideality World := .ofRank rank

/-- At the actual world Jones tells his neighbours that he is coming and does not go. -/
def actual : World := (false, true)

/-- In the standard of the example, `A` is obligatory in the context `C` if and only if all worlds
of least rank in `C` belong to `A`. -/
theorem ought_iff {w : World} {C A : Set World} :
    standard.Ought w C A ↔ ∀ v, v ∈ C → (∀ u ∈ C, rank v ≤ rank u) → v ∈ A :=
  ⟨fun h _ hv hle => h (Ideality.mem_select_ofRank.mpr ⟨hv, hle⟩),
    fun h v hv => let hv := Ideality.mem_select_ofRank.mp hv; h v hv.1 hv.2⟩

/-- The dyadic reading of Chisholm's sentences has a model. -/
theorem dyadic_consistent :
    standard.Ought actual Set.univ go ∧ standard.Ought actual go tell ∧
      standard.Ought actual goᶜ tellᶜ ∧ actual ∉ go := by
  simp only [ought_iff, go, tell, actual, Set.mem_univ, Set.mem_compl_iff, Set.mem_ofPred_eq]
  decide

/-- In the same model `O(tell)` does not survive the additional information that Jones does not
go: the context of a conditional obligation cannot be strengthened freely. -/
theorem not_ought_tell_of_not_go :
    standard.Ought actual Set.univ tell ∧ ¬ standard.Ought actual goᶜ tell := by
  simp only [ought_iff, go, tell, actual, Set.mem_univ, Set.mem_compl_iff, Set.mem_ofPred_eq]
  decide

end DeonticLogic.Chisholm
