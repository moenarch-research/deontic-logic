/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import DeonticLogic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Set.Insert

/-! Each definition holds in one case and fails in another, and the hypotheses of the main
theorems can be satisfied together and are needed. -/

namespace DeonticLogicTest.Sanity

open ModalLogic DeonticLogic

/-! ### Monadic obligation -/

/-- The only ideal alternative is `true`, from both worlds. -/
def heaven : Frame Bool := ⟨fun _ v => v = true⟩

/-- What ought to be need not be, and what is need not be what ought to be. -/
example : Ought heaven false (· = true) ∧ ¬ Ought heaven false (· = false) :=
  ⟨fun _ h => h, fun h => Bool.noConfusion (h true rfl)⟩

/-- Without ideal alternatives everything ought to be, also `P` together with its negation. So
`Ought.not_ought_not` needs a serial frame. -/
example (P : Bool → Prop) : let dead : Frame Bool := ⟨fun _ _ => False⟩
    Ought dead true P ∧ Ought dead true fun v => ¬ P v :=
  ⟨fun _ h => h.elim, fun _ h => h.elim⟩

/-- Ability is truth at some available alternative, so opposite things can both be possible, and
without alternatives nothing is. -/
example : let free : Frame Bool := ⟨fun _ _ => True⟩
    Can free true (· = true) ∧ Can free true (· = false) ∧
      ∀ P, ¬ Can (⟨fun _ _ => False⟩ : Frame Bool) true P :=
  ⟨⟨true, trivial, rfl⟩, ⟨false, trivial, rfl⟩, fun _ ⟨_, h, _⟩ => h⟩

/-! ### Conditional obligation -/

section Dyadic

open Ideality ModalLogic.Counterfactual

/-- The natural numbers, where a smaller number is more ideal. -/
abbrev small : Ideality ℕ := ofRank id

/-- The most ideal world of a context is its least element. -/
example : small.select 7 {n | 3 ≤ n} = {3} := by
  ext n
  rw [mem_select_ofRank]
  simp only [Set.mem_ofPred_eq, id, Set.mem_singleton_iff]
  exact ⟨fun h => le_antisymm (h.2 3 le_rfl) h.1, fun h => h ▸ ⟨le_rfl, fun _ hu => hu⟩⟩

/-- Worlds of the same rank are all selected. -/
example : (ofRank (fun _ : Bool => 0)).select true Set.univ = Set.univ :=
  Set.eq_univ_of_forall fun _ => mem_select_ofRank.mpr ⟨trivial, fun _ _ => le_rfl⟩

/-- Ideal means least, and not undominated: if two worlds cannot be compared, none is selected,
and everything ought to be. -/
example (A : Set Bool) :
    (ofRank fun b : Bool => ({b} : Set Bool)).Ought true Set.univ A := by
  intro v hv
  have h := (mem_select_ofRank.mp hv).2 (!v) trivial
  simp at h

/-- Obligation, prohibition and indifference. With two best worlds, what holds at one of them is
permitted and not obligatory. Its negation is permitted as well. -/
example : let I := ofRank fun n : Fin 3 => n.val / 2
    I.Permitted 0 Set.univ {0} ∧ I.Permitted 0 Set.univ {0}ᶜ ∧ ¬ I.Ought 0 Set.univ {0} ∧
      ¬ I.Permitted 0 Set.univ {2} ∧ I.Ought 0 Set.univ {2}ᶜ := by
  have h (v : Fin 3) : v ∈ (ofRank fun n : Fin 3 => n.val / 2).select 0 Set.univ ↔ v ≠ 2 := by
    simp only [mem_select_ofRank, Set.mem_univ, true_and, forall_const]
    revert v; decide
  simp only [permitted_iff, Ideality.Ought, Would, Set.subset_def, h, Set.mem_singleton_iff,
    Set.mem_compl_iff]
  decide

/-- `O(A | C)` with a ranking is about all of `C` exactly if it has no exceptions: an obligation
that survives every strengthening of the context is a strict implication. -/
theorem exceptionless_ofRank_iff {World Rank : Type*} [Preorder Rank] (rank : World → Rank)
    (w : World) (C A : Set World) : (ofRank rank).Exceptionless w C A ↔ C ⊆ A := by
  refine ⟨fun h v hv => ?_, fun h D _ => ((success_ofRank rank) w _).trans
    (Set.inter_subset_left.trans h)⟩
  refine h {v} ⟨v, hv, rfl⟩ (mem_select_ofRank.mpr ⟨⟨hv, rfl⟩, ?_⟩)
  rintro _ ⟨-, rfl⟩
  exact le_rfl

/-- Among numbers from 3, being at least 2 is an obligation without exceptions. Being 3 is an
obligation with exceptions. -/
example : small.Exceptionless 0 {n | 3 ≤ n} {n | 2 ≤ n} ∧ small.Ought 0 {n | 3 ≤ n} {3} ∧
    ¬ small.Exceptionless 0 {n | 3 ≤ n} {3} := by
  refine ⟨(exceptionless_ofRank_iff ..).mpr fun n (h : 3 ≤ n) => show 2 ≤ n by omega,
    fun n h => ?_, fun h => ?_⟩
  · exact le_antisymm ((mem_select_ofRank.mp h).2 3 (le_refl 3)) (mem_select_ofRank.mp h).1
  · exact absurd ((exceptionless_ofRank_iff ..).mp h (show 3 ≤ 4 by omega)) (by simp)

/-- `Exceptionless` only speaks about strengthenings that leave something of the context, so in an
empty context it holds, and it does not give an obligation there: `Exceptionless.ought` needs a
nonempty context. -/
example : let I : Ideality Bool := ⟨fun _ _ => Set.univ⟩
    I.Exceptionless true ∅ ∅ ∧ ¬ I.Ought true ∅ ∅ :=
  ⟨fun _ ⟨_, h⟩ => h.1.elim, fun h => h (Set.mem_univ true)⟩

/-- Rankings by natural numbers have best worlds in every nonempty context. Rankings by integers
need not, and neither does the standard of a frame without ideal alternatives. -/
example : small.Total ∧ ¬ (ofRank (id : ℤ → ℤ)).Total ∧
    ¬ (ofFrame (⟨fun _ _ => False⟩ : Frame Bool)).Total :=
  ⟨total_ofRank_nat _, fun h => (h 0 Set.univ ⟨0, trivial⟩).elim fun _ hv =>
      ofRank_int_ought 0 ∅ hv,
    fun h => (h true Set.univ ⟨true, trivial⟩).elim fun _ hv => hv.1⟩

/-- A standard that finds `0` best among all three worlds, and `1` best if only `0` and `1` are
left. -/
def fickle : Ideality (Fin 3) := ⟨fun _ C => {v | v = 0 ∧ 2 ∈ C ∨ v = 1 ∧ 2 ∉ C}⟩

/-- It is not coherent, and what is permitted cannot be added to the context: `O({0})` holds,
`{0, 1}` is permitted, and `O({0} | {0, 1})` fails. -/
example : ¬ fickle.Coherent ∧ fickle.Ought 0 Set.univ {0} ∧ fickle.Permitted 0 Set.univ {0, 1} ∧
    ¬ fickle.Ought 0 (Set.univ ∩ {0, 1}) {0} := by
  have h₁ : fickle.Ought 0 Set.univ {0} := by
    rintro v (h | h)
    exacts [h.1, (h.2 trivial).elim]
  have h₂ : fickle.Permitted 0 Set.univ {0, 1} :=
    permitted_iff.mpr ⟨0, .inl ⟨rfl, trivial⟩, .inl rfl⟩
  have h₃ : ¬ fickle.Ought 0 (Set.univ ∩ {0, 1}) {0} := fun h =>
    absurd (h (show (1 : Fin 3) ∈ _ from .inr ⟨rfl, by simp⟩)) (by simp)
  exact ⟨fun h => h₃ (h.ought_inter h₁ h₂), h₁, h₂, h₃⟩

/-- For the standard of a frame, the most ideal worlds of a context are the ideal alternatives in
it. In a context that no ideal alternative satisfies, everything ought to be. -/
example : (ofFrame heaven).select false Set.univ = {true} ∧
    (ofFrame heaven).Ought false {false} ∅ ∧ ¬ (ofFrame heaven).Ought false Set.univ {false} :=
  ⟨Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩,
    fun _ h => Bool.noConfusion (h.1.symm.trans h.2),
    fun h => Bool.noConfusion (h (show true ∈ _ from ⟨rfl, trivial⟩))⟩

end Dyadic

/-! ### Chisholm -/

/-- What is best in Chisholm's model: going and telling; if he does not go, not telling. -/
example : Chisholm.standard.select Chisholm.actual Set.univ = {(true, true)} ∧
    Chisholm.standard.select Chisholm.actual Chisholm.goᶜ = {(false, false)} := by
  constructor <;> ext v <;> refine Ideality.mem_select_ofRank.trans ?_ <;>
    simp only [Chisholm.go, Set.mem_univ, Set.mem_compl_iff, Set.mem_ofPred_eq,
      Set.mem_singleton_iff] <;> revert v <;> decide

/-! ### Agency -/

section Stit

open Stit

/-- Two moments, `false` before `true`, and three histories. The histories `0` and `1` go through
both moments, `2` leaves after the first. A history shows the agent's choice by `label`. -/
def tree (label : Fin 3 → ℕ) : BranchingFrame Bool (Fin 3) Unit where
  traverses m h := m = true → h ≠ 2
  choice _ _ := Setoid.comap (fun h => label h.1) ⊥

/-- At the first moment the histories `0` and `1` are undivided. A choice that separates `2` from
them is allowed, and a choice between `0` and `1` is not. -/
example : NoChoiceBetweenUndivided (tree ![0, 0, 1]) false ∧
    ¬ NoChoiceBetweenUndivided (tree ![0, 1, 1]) false := by
  constructor
  · rintro _ ⟨h, _⟩ ⟨k, _⟩ ⟨n, hn, hh, hk⟩
    obtain rfl : n = true := by revert hn; cases n <;> decide
    have key : ∀ h k : Fin 3, h ≠ 2 → k ≠ 2 → (![0, 0, 1] : Fin 3 → ℕ) h = ![0, 0, 1] k := by decide
    exact key h k (hh rfl) (hk rfl)
  · intro h
    have h := h () ⟨0, by simp [tree]⟩ ⟨1, by simp [tree]⟩
      ⟨true, by decide, by simp [tree], by simp [tree]⟩
    exact absurd (show (0 : ℕ) = 1 from h) (by decide)

/-- After the last moment there is nothing to be undivided at, so there every choice is allowed. -/
example (label : Fin 3 → ℕ) : NoChoiceBetweenUndivided (tree label) true := by
  rintro _ _ _ ⟨n, hn, -⟩
  exact absurd hn (by cases n <;> decide)

/-- Two agents and the four combinations of what they do. Each agent's choice fixes only their own
part. -/
def table : BranchingFrame Unit (Bool × Bool) Bool where
  traverses _ _ := True
  choice _ a := Setoid.comap (fun h => cond a h.1.1 h.1.2) ⊥

/-- A history of this frame. -/
abbrev hist (a b : Bool) : table.Through () := ⟨(a, b), trivial⟩

/-- If only `available` histories can be reached, an agent can ensure what holds in a whole choice
cell with a reachable history. So the first agent can ensure that their own part is `true`, but not
that both parts are, although this can happen. -/
example : let all : Frame (table.Through ()) := ⟨fun _ _ => True⟩
    CanEnsure all true (hist false false) (fun h => h.1.1 = true) ∧
      ¬ CanEnsure all true (hist false false) (fun h => h.1 = (true, true)) ∧
      Can all (hist false false) (fun h => h.1 = (true, true)) := by
  refine ⟨⟨hist true false, trivial, fun k hk => Eq.symm hk⟩, ?_, ⟨hist true true, trivial, rfl⟩⟩
  rintro ⟨h, -, hh⟩
  exact Bool.noConfusion (congrArg Prod.snd (hh (hist h.1.1 false) rfl))

/-- Ability depends on what is available, and it does not mean that one does it: here the first
agent can ensure `true` from `false`, does not see to it, and cannot do so if only the present
history is available. -/
example : ¬ Cstit (F := table) true (hist false false) (fun h => h.1.1 = true) ∧
    ¬ CanEnsure ⟨(· = ·)⟩ (F := table) true (hist false false) fun h => h.1.1 = true :=
  ⟨fun h => Bool.noConfusion h.apply, fun ⟨_, h, hh⟩ => Bool.noConfusion
    ((congrArg (fun h : table.Through () => h.1.1) h).trans hh.apply)⟩

/-- Seeing to it is stronger than truth, and deliberately seeing to it is stronger still. -/
example : ¬ Cstit (F := table) true (hist true true) (fun h => h.1.2 = true) ∧
    Cstit (F := table) true (hist true true) (fun _ => True) ∧
    ¬ Dstit (F := table) true (hist true true) (fun _ => True) ∧
    Dstit (F := table) true (hist true true) (fun h => h.1.1 = true) :=
  ⟨fun h => Bool.noConfusion (h (hist true false) rfl), fun _ _ => trivial,
    Settled.not_dstit fun _ => trivial, fun _ hk => Eq.symm hk,
    fun h => Bool.noConfusion (h (hist false true))⟩

/-- The agents of `table` are independent. If both control the same part, they are not, and then
they can see to opposite things. -/
example : Independent table () ∧
    let same : BranchingFrame Unit Bool Bool := ⟨fun _ _ => True, fun _ _ => ⊥⟩
    ¬ Independent same () ∧ Cstit (F := same) (m := ()) true ⟨true, trivial⟩ (fun h => h.1 = true) ∧
      Cstit (F := same) (m := ()) false ⟨false, trivial⟩ fun h => ¬ h.1 = true := by
  refine ⟨fun f => ⟨hist (f true).1.1 (f false).1.2, by rintro (_ | _) <;> rfl⟩, fun h => ?_,
    fun _ hk => ?_, fun _ hk => ?_⟩
  · obtain ⟨k, hk⟩ := h fun a => ⟨a, trivial⟩
    exact Bool.noConfusion (congrArg Subtype.val ((hk true).trans (hk false).symm))
  · exact (congrArg Subtype.val hk).symm
  · exact fun ht => Bool.noConfusion ((congrArg Subtype.val hk).trans ht)

end Stit

end DeonticLogicTest.Sanity
