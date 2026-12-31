/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import ModalLogic.Frame

/-!
# Monadic deontic logic

Standard deontic logic reads obligation as truth in all ideal alternatives. Ability is read as
truth in some available alternative, over a second frame. The two frames are independent, so
"ought implies can" is a condition that relates them.

## Main statements

* `ought_implies_can_iff`: every obligation at `w` can be fulfilled if and only if some ideal
  alternative is available.
-/

@[expose] public section

universe u

namespace DeonticLogic

open ModalLogic

variable {World : Type u}

/-- `Ought ideal w P`: at `w`, `P` holds in every ideal alternative. -/
def Ought (ideal : Frame World) (w : World) (P : World → Prop) : Prop :=
  ideal.Box P w

/-- `Can available w P`: at `w`, `P` holds in some available alternative. -/
def Can (available : Frame World) (w : World) (P : World → Prop) : Prop :=
  available.Dia P w

variable {ideal available : Frame World} {w : World} {P Q : World → Prop}

/-- What follows from something obligatory is obligatory. Ross’s paradox is an instance. -/
theorem Ought.mono (h : Ought ideal w P) (hPQ : ∀ v, P v → Q v) : Ought ideal w Q :=
  Frame.Box.mono h hPQ

/-- A conjunction is obligatory if and only if both parts are. -/
theorem ought_and_iff :
    Ought ideal w (fun v => P v ∧ Q v) ↔ Ought ideal w P ∧ Ought ideal w Q :=
  Frame.box_and_iff

/-- On a serial frame there are no conflicting obligations. -/
theorem Ought.not_ought_not (h : Ought ideal w P) (hs : ideal.Serial) :
    ¬ Ought ideal w fun v => ¬ P v :=
  hs.not_box_not h

/-- **Ought implies can**, for all propositions at once, holds exactly when some ideal alternative
is available. -/
theorem ought_implies_can_iff :
    (∀ P, Ought ideal w P → Can available w P) ↔
      ∃ v, ideal.access w v ∧ available.access w v :=
  ⟨fun h => let ⟨v, hv, hi⟩ := h (ideal.access w) fun _ hv => hv; ⟨v, hi, hv⟩,
    fun ⟨v, hi, hv⟩ _ hP => ⟨v, hv, hP v hi⟩⟩

end DeonticLogic
