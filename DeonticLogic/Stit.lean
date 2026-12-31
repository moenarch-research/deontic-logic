/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import DeonticLogic.Monadic
public import Mathlib.Order.Setoid.Basic

/-!
# STIT semantics of agency

In "seeing to it that" (STIT) semantics, moments lie on histories and each agent partitions the
histories through a moment into choice cells. An agent sees to it that `P` when `P` holds on every
history in the cell of the agent's choice.

This file defines the local semantics at a moment: the Chellas operator `Cstit`, the deliberative
operator `Dstit`, which also requires that `P` was not settled anyway, and the ability to ensure
an outcome. The order of moments and the independence of agents are stated as separate conditions.

## Main statements

* `Cstit.apply`, `cstit_congr`, `cstit_and_iff`: the operator is factive, constant on choice cells,
  and commutes with conjunction.
* `Settled.not_dstit`: no one deliberatively sees to it that what is settled holds.
* `Cstit.dstit_of_canEnsure_not`: an available alternative that ensures the opposite turns a
  Chellas stit into a deliberative one.
* `Independent.not_cstit_not`: independent agents cannot see to it that opposite things hold.
-/

@[expose] public section

namespace DeonticLogic.Stit

open ModalLogic

variable {Moment History Agent : Type*}

/-- Moments, histories through them, and each agent's choices at each moment. -/
structure BranchingFrame (Moment History Agent : Type*) where
  /-- `traverses m h`: the history `h` passes through the moment `m`. -/
  traverses : Moment → History → Prop
  /-- Two histories through `m` are related when the agent's choice at `m` does not separate
  them. -/
  choice : (m : Moment) → Agent → Setoid {h : History // traverses m h}

/-- The histories through a moment. -/
abbrev BranchingFrame.Through (F : BranchingFrame Moment History Agent) (m : Moment) :=
  {h : History // F.traverses m h}

variable {F : BranchingFrame Moment History Agent} {m : Moment} {a b : Agent}
  {h k : F.Through m} {P Q : F.Through m → Prop}

/-- `P` holds on every history through the moment. -/
def Settled (P : F.Through m → Prop) : Prop := ∀ h, P h

/-- The Chellas operator: on the history `h`, the agent `a` sees to it that `P`. -/
def Cstit (a : Agent) (h : F.Through m) (P : F.Through m → Prop) : Prop :=
  ∀ k, (F.choice m a).r h k → P k

/-- The deliberative operator: `a` sees to it that `P`, and `P` was not settled. -/
def Dstit (a : Agent) (h : F.Through m) (P : F.Through m → Prop) : Prop :=
  Cstit a h P ∧ ¬ Settled P

/-- Every combination of the agents' choices at `m` is realized on some history. -/
def Independent (F : BranchingFrame Moment History Agent) (m : Moment) : Prop :=
  ∀ choice : Agent → F.Through m, ∃ h, ∀ a, (F.choice m a).r (choice a) h

/-- No choice at `m` separates histories that are still together at a later moment. -/
def NoChoiceBetweenUndivided [LT Moment] (F : BranchingFrame Moment History Agent)
    (m : Moment) : Prop :=
  ∀ (a : Agent) (h k : F.Through m),
    (∃ n, m < n ∧ F.traverses n h ∧ F.traverses n k) → (F.choice m a).r h k

/-- Seeing to it that `P` is factive. -/
theorem Cstit.apply (hP : Cstit a h P) : P h :=
  hP h ((F.choice m a).refl h)

/-- What an agent sees to is the same on all histories of a choice cell. -/
theorem cstit_congr (hk : (F.choice m a).r h k) : Cstit a h P ↔ Cstit a k P :=
  ⟨fun hP j hj => hP j ((F.choice m a).trans hk hj),
    fun hP j hj => hP j ((F.choice m a).trans ((F.choice m a).symm hk) hj)⟩

/-- An agent sees to a conjunction, in the sense of Chellas, if and only if the agent sees to both
parts. -/
theorem cstit_and_iff : Cstit a h (fun k => P k ∧ Q k) ↔ Cstit a h P ∧ Cstit a h Q :=
  ⟨fun hP => ⟨fun k hk => (hP k hk).1, fun k hk => (hP k hk).2⟩,
    fun hP k hk => ⟨hP.1 k hk, hP.2 k hk⟩⟩

/-- In the sense of Chellas every agent sees to what is settled. -/
theorem Settled.cstit (hP : Settled P) : Cstit a h P := fun k _ => hP k

/-- No agent deliberatively sees to what is settled. -/
theorem Settled.not_dstit (hP : Settled P) : ¬ Dstit a h P := fun hd => hd.2 hP

/-- Independent agents cannot see to it that opposite things hold. -/
theorem Independent.not_cstit_not (hF : Independent F m) (hab : a ≠ b) (hP : Cstit a h P) :
    ¬ Cstit b k fun j => ¬ P j := by
  classical
  intro hn
  obtain ⟨j, hj⟩ := hF fun c => if c = a then h else k
  have hja : (F.choice m a).r h j := by simpa using hj a
  have hjb : (F.choice m b).r k j := by simpa [hab.symm] using hj b
  exact hn j hjb (hP j hja)

/-! ### Ability -/

/-- `CanEnsure available a h P`: on some available history, `a` sees to it that `P`. -/
def CanEnsure (available : Frame (F.Through m)) (a : Agent) (h : F.Through m)
    (P : F.Through m → Prop) : Prop :=
  Can available h fun k => Cstit a k P

variable {available : Frame (F.Through m)}

/-- What can be ensured can happen. The converse fails when the outcome varies within a cell. -/
theorem CanEnsure.can (hP : CanEnsure available a h P) : Can available h P :=
  let ⟨k, hk, hc⟩ := hP
  ⟨k, hk, hc.apply⟩

/-- If the agent could also have ensured the opposite, seeing to it that `P` is deliberative. -/
theorem Cstit.dstit_of_canEnsure_not (hP : Cstit a h P)
    (hn : CanEnsure available a h fun k => ¬ P k) : Dstit a h P :=
  ⟨hP, fun hs => let ⟨k, _, hk⟩ := hn.can; hk (hs k)⟩

end DeonticLogic.Stit
