/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import DeonticLogic

/-! Worked examples. -/

namespace DeonticLogicTest

open ModalLogic DeonticLogic

/-- An obligation that cannot be fulfilled: the only ideal alternative is not available. -/
example : Ought ⟨fun _ v => v = true⟩ false (· = true) ∧
    ¬ Can ⟨fun _ v => v = false⟩ false (· = true) :=
  ⟨fun _ hv => hv, fun ⟨_, hv, ht⟩ => Bool.noConfusion (hv.symm.trans ht)⟩

open Chisholm in
/-- Chisholm's standard is coherent, so telling remains obligatory once Jones goes. -/
example : standard.Ought actual (Set.univ ∩ go) tell :=
  (Ideality.coherent_ofRank rank).ought_inter not_ought_tell_of_not_go.1
    (dyadic_consistent.1.not_ought_compl (Ideality.total_ofRank_nat rank _ _ ⟨actual, trivial⟩))

open Stit in
/-- One moment, two histories, and one agent whose choice separates them. -/
def light : BranchingFrame Unit Bool Unit where
  traverses _ _ := True
  choice _ _ := ⊥

open Stit in
/-- The agent deliberatively sees to it that the light is on. -/
example : Dstit (F := light) (m := ()) () ⟨true, trivial⟩ (fun h => h.1 = true) :=
  ⟨fun _ hk => (congrArg Subtype.val hk).symm, fun hs => Bool.noConfusion (hs ⟨false, trivial⟩)⟩

end DeonticLogicTest
