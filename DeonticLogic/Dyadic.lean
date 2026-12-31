/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import DeonticLogic.Monadic
public import Mathlib.Data.Nat.Find
public import ModalLogic.Counterfactual

/-!
# Dyadic deontic logic

Conditional obligation `O(A | C)`, "given `C`, it ought to be that `A`", is evaluated with an
ideality standard: a selection function that picks the most ideal worlds in each context `C`. The
obligation holds when all of them are `A`-worlds.

The truth clause is that of the counterfactual conditional in `ModalLogic.Counterfactual`. A
separate structure is used so that a closeness ordering is not mistaken for an ideality ordering.

## Main definitions

* `Ideality`: an ideality standard, with `Ideality.Ought` and its dual `Ideality.Permitted`.
* `Ideality.ofRank`: the standard that selects the worlds of least rank in a context.
* `Ideality.ofFrame`: the standard given by the ideal alternatives of a monadic frame, which
  reduces `O(A | C)` to `O(C → A)`.

## Main statements

* `Ideality.permitted_iff`, `Ideality.ought_implies_can_iff`: permission is truth at some selected
  world, and ought implies can when some selected world is available.
* `Ideality.Coherent.ought_inter`: under choice coherence, a context can be strengthened by
  anything permitted in it.
* `Ideality.ofFrame_ought_inter`, `Ideality.ofFrame_ought_compl`: the monadic reduction allows
  strengthening by anything, and makes a violated obligation imply every obligation.
-/

@[expose] public section

namespace DeonticLogic

open ModalLogic ModalLogic.Counterfactual

/-- An ideality standard: the most ideal worlds of each context, as seen from each world. -/
structure Ideality (World : Type*) where
  /-- The most ideal worlds of a context. -/
  select : Selector World

namespace Ideality

variable {World Rank : Type*} (I : Ideality World) (w : World) (C A B D : Set World)

/-- Conditional obligation `O(A | C)`: every most ideal `C`-world is an `A`-world. -/
def Ought : Prop := Would I.select w C A

/-- Conditional permission `P(A | C)`, the dual of obligation. -/
def Permitted : Prop := ¬ I.Ought w C Aᶜ

/-- The obligation survives every strengthening of the context `C` to a nonempty `C ∩ D`. -/
def Exceptionless : Prop :=
  ∀ D : Set World, (C ∩ D).Nonempty → I.Ought w (C ∩ D) A

/-- Every nonempty context has a most ideal world. -/
def Total : Prop :=
  ∀ w (C : Set World), C.Nonempty → HasSelection I.select w C

/-- Choice coherence: when some most ideal `C`-world is a `D`-world, the most ideal
`C ∩ D`-worlds are among the most ideal `C`-worlds. -/
def Coherent : Prop :=
  ∀ w (C D : Set World), (I.select w C ∩ D).Nonempty → I.select w (C ∩ D) ⊆ I.select w C

variable {I w C A B D}

/-! ### General laws -/

/-- In a given context a conjunction is obligatory if and only if both parts are. -/
theorem ought_inter_iff : I.Ought w C (A ∩ B) ↔ I.Ought w C A ∧ I.Ought w C B :=
  would_inter_iff

/-- What follows from something obligatory in a context is obligatory in that context. -/
theorem Ought.mono (h : I.Ought w C A) (hAB : A ⊆ B) : I.Ought w C B :=
  Would.mono h hAB

/-- There are no conflicting obligations in a context that has a most ideal world. -/
theorem Ought.not_ought_compl (h : I.Ought w C A) (hC : HasSelection I.select w C) :
    ¬ I.Ought w C Aᶜ :=
  Would.not_would_compl h hC

/-- `A` is permitted in a context if and only if some most ideal world of the context belongs to
`A`. -/
theorem permitted_iff : I.Permitted w C A ↔ ∃ v ∈ I.select w C, v ∈ A := by
  constructor
  · intro h
    by_contra hn
    exact h fun v hv hA => hn ⟨v, hv, hA⟩
  · rintro ⟨v, hv, hA⟩ h
    exact h hv hA

/-- In a context without a most ideal world, everything is obligatory and nothing is permitted. -/
theorem ought_of_not_hasSelection (h : ¬ HasSelection I.select w C) (A : Set World) :
    I.Ought w C A ∧ ¬ I.Permitted w C A :=
  ⟨fun v hv => (h ⟨v, hv⟩).elim, fun hp => hp fun v hv => (h ⟨v, hv⟩).elim⟩

/-- Conditional **ought implies can**: every obligation in a context can be fulfilled if and only
if some most ideal world of the context is available. -/
theorem ought_implies_can_iff {available : Frame World} :
    (∀ A : Set World, I.Ought w C A → Can available w (· ∈ A)) ↔
      ∃ v ∈ I.select w C, available.access w v :=
  ⟨fun h => let ⟨v, hv, hs⟩ := h (I.select w C) fun _ hv => hv; ⟨v, hs, hv⟩,
    fun ⟨v, hs, hv⟩ _ hA => ⟨v, hv, hA hs⟩⟩

/-- An exceptionless obligation is an obligation, if the context is not empty. -/
theorem Exceptionless.ought (h : I.Exceptionless w C A) (hC : C.Nonempty) : I.Ought w C A := by
  simpa using h Set.univ (by simpa using hC)

/-- Restricted strengthening of the context: whatever is permitted in a context can be added to it
without losing obligations. -/
theorem Coherent.ought_inter (hI : I.Coherent) (hA : I.Ought w C A) (hD : I.Permitted w C D) :
    I.Ought w (C ∩ D) A :=
  (hI w C D (permitted_iff.mp hD)).trans hA

/-! ### Standards from a ranking -/

/-- The most ideal worlds are those of least rank in the context, the same from every world. -/
def ofRank [Preorder Rank] (rank : World → Rank) : Ideality World :=
  ⟨leastSelection fun _ => rank⟩

/-- The most ideal worlds of a ranking are the worlds of the context whose rank is at most that of
every world of the context. -/
theorem mem_select_ofRank [Preorder Rank] {rank : World → Rank} {v : World} :
    v ∈ (ofRank rank).select w C ↔ v ∈ C ∧ ∀ u ∈ C, rank v ≤ rank u :=
  ⟨fun h => ⟨h.1, fun u hu => h.2.2 ⟨u, hu, rfl⟩⟩,
    fun h => ⟨h.1, ⟨v, h.1, rfl⟩, by rintro _ ⟨u, hu, rfl⟩; exact h.2 u hu⟩⟩

/-- The most ideal worlds of a ranking belong to the context. -/
theorem success_ofRank [Preorder Rank] (rank : World → Rank) : Success (ofRank rank).select :=
  success_leastSelection _

/-- Every standard that is given by a ranking is coherent. -/
theorem coherent_ofRank [Preorder Rank] (rank : World → Rank) : (ofRank rank).Coherent := by
  rintro w C D ⟨d, hd, hdD⟩ v hv
  rw [mem_select_ofRank] at hd hv ⊢
  exact ⟨hv.1.1, fun u hu => (hv.2 d ⟨hd.1, hdD⟩).trans (hd.2 u hu)⟩

/-- A ranking by natural numbers always has most ideal worlds. -/
theorem total_ofRank_nat (rank : World → ℕ) : (ofRank rank).Total := by
  classical
  rintro w C ⟨c, hc⟩
  have h : ∃ n, ∃ v ∈ C, rank v = n := ⟨rank c, c, hc, rfl⟩
  obtain ⟨v, hv, hn⟩ := Nat.find_spec h
  exact ⟨v, mem_select_ofRank.mpr ⟨hv, fun u hu => hn ▸ Nat.find_min' h ⟨u, hu, rfl⟩⟩⟩

/-- A ranking by integers need not: with no best world, everything is obligatory. -/
theorem ofRank_int_ought (w : ℤ) (A : Set ℤ) : (ofRank (id : ℤ → ℤ)).Ought w Set.univ A := by
  intro v hv
  have h := (mem_select_ofRank.mp hv).2 (v - 1) trivial
  simp only [id] at h
  omega

/-! ### Reduction to monadic obligation -/

/-- The most ideal worlds of a context are the ideal alternatives that satisfy it. -/
def ofFrame (ideal : Frame World) : Ideality World :=
  ⟨accessibleSelection ideal⟩

variable {ideal : Frame World}

/-- For the reduction, `O(A | C)` is `O(C → A)`. -/
theorem ofFrame_ought_iff :
    (ofFrame ideal).Ought w C A ↔ DeonticLogic.Ought ideal w fun v => v ∈ C → v ∈ A :=
  would_accessibleSelection_iff

/-- For the reduction, obligation in the trivial context is monadic obligation. -/
theorem ofFrame_ought_univ_iff :
    (ofFrame ideal).Ought w Set.univ A ↔ DeonticLogic.Ought ideal w (· ∈ A) := by
  rw [ofFrame_ought_iff]
  exact ⟨fun h v hv => h v hv trivial, fun h v hv _ => h v hv⟩

/-- The reduction allows unrestricted strengthening of the context, so it cannot express an
obligation with exceptions. -/
theorem ofFrame_ought_inter (h : (ofFrame ideal).Ought w C A) (D : Set World) :
    (ofFrame ideal).Ought w (C ∩ D) A :=
  fun _ hv => h ⟨hv.1, hv.2.1⟩

/-- The reduction trivializes contrary-to-duty obligations: if `A` ought to be, then given that it
is not, everything ought to be. -/
theorem ofFrame_ought_compl (h : (ofFrame ideal).Ought w Set.univ A) (B : Set World) :
    (ofFrame ideal).Ought w Aᶜ B :=
  fun _ hv => absurd (h ⟨hv.1, trivial⟩) hv.2

end Ideality

end DeonticLogic
