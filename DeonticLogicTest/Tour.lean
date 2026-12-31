/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import DeonticLogic
import Mathlib.Tactic.DeriveFintype

/-!
# A promise for Saturday

You have promised a friend to help them move on Saturday. So you ought to help. If you do not
help, you ought at least to call and say so. Now it is Saturday, and you do not help. What ought
you to do?

You ought to call. But this small story has caused logicians a lot of trouble. The second duty
matters only because the first one is broken. The simplest logic of “ought” cannot express that,
as we shall see.

**Deontic logic** is the logic of what ought to be, what may be, and what must not be.
-/

namespace DeonticLogicTest.Tour

open ModalLogic DeonticLogic

/-- The three ways in which Saturday can go. -/
inductive Saturday | help | call | silence
  deriving DecidableEq, Fintype

open Saturday

/-!
# A duty is what the best cases have in common

Some of these Saturdays are better than others. Helping is best. Not helping, but calling, comes
next. Staying away in silence is worst.

```figure
silence (0,0) "silence" "rank 2"
call (1.7,0) "call" "rank 1"
help (3.4,0) "help" "rank 0" .accent
silence -> call "better"
call -> help "better"
caption: The smaller the rank, the better the Saturday.
```

`O(A | C)` says: given `C`, it ought to be that `A`. It is true if `A` holds in all of the best
cases among those in which `C` holds. Here `C` is what we take as given. If nothing is given, `C`
is the set `univ` of all cases.
-/

def rank : Saturday → ℕ
  | help => 0
  | call => 1
  | silence => 2

/-- The most ideal cases among those given are the ones of least rank. -/
def promise : Ideality Saturday := .ofRank rank

/-- For three cases, this can be decided by comparing ranks. -/
instance (w : Saturday) (C A : Set Saturday) [DecidablePred (· ∈ C)]
    [DecidablePred (· ∈ A)] : Decidable (promise.Ought w C A) :=
  decidable_of_iff (∀ v, v ∈ C ∧ (∀ u ∈ C, rank v ≤ rank u) → v ∈ A)
    (forall_congr' fun _ => imp_congr_left Ideality.mem_select_ofRank.symm)

/-- You ought to help. Given that you do not, you ought to call. -/
example (today : Saturday) :
    promise.Ought today Set.univ {help} ∧ promise.Ought today {help}ᶜ {call} := by
  revert today; decide

/-!
Both sentences are true together, also on a Saturday on which you do not help. The first duty has
not gone away. It is about all cases, and the second is about what is left of them.

# Why one kind of “ought” is not enough

The older reading has no `C`. There are ideal cases, and `Ought P` says that `P` holds in all of
them. How should one then write “if you do not help, you ought to call”? There are two places for
the “if”, and both go wrong.

One can say: *if* you do not help, *then it ought to be* that you call. But in the ideal cases you
help. So as soon as you do not help, it ought to be that you help and that you call, and no case
is of both kinds. The story becomes contradictory, provided that there is always an ideal case
(`Serial`).
-/

example {ideal : Frame Saturday} (exists_ideal : ideal.Serial) (today : Saturday) :
    ¬ (Ought ideal today (· = help) ∧ (today ≠ help → Ought ideal today (· = call)) ∧
      today ≠ help) := by
  rintro ⟨duty, otherwise, broken⟩
  obtain ⟨v, hv⟩ := exists_ideal today
  exact Saturday.noConfusion ((duty v hv).symm.trans (otherwise broken v hv))

/-!
Or one can say: *it ought to be that*, if you do not help, you call. This is true, since you help
in all ideal cases. But for the same reason it ought to be that, if you do not help, you keep
silent.
-/

example {ideal : Frame Saturday} {today : Saturday}
    (duty : Ought ideal today (· = help)) :
    Ought ideal today (fun v => v ≠ help → v = silence) :=
  fun v hv h => absurd (duty v hv) h

/-!
This is no accident of the example. With this reading, a broken duty makes everything a duty: if
`A` ought to be, then given that it is not, every `B` ought to be.
-/

example {World : Type} {ideal : Frame World} {w : World} {A : Set World}
    (h : (Ideality.ofFrame ideal).Ought w Set.univ A) (B : Set World) :
    (Ideality.ofFrame ideal).Ought w Aᶜ B :=
  Ideality.ofFrame_ought_compl h B

/-!
The philosopher Roderick Chisholm described the problem in 1963, with a story of four sentences.
The library proves that his story is contradictory if it is read with one kind of “ought”, one
“if” inside it and the other outside (`Chisholm.monadic_inconsistent`), and that it has a model
with `O(A | C)` (`Chisholm.dyadic_consistent`).

# A duty may end when you learn more

With `O(A | C)`, more information can put an end to a duty. As long as nothing is known, you ought
to help or to call. Given that you keep silent, that is no longer so. Which information is
harmless? Whatever is **permitted**, and `D` is permitted if not-`D` is not a duty. In a ranking,
a permitted `D` can be added to what is given, and all duties remain.
-/

example (today : Saturday) :
    promise.Ought today Set.univ {help, call} ∧
      ¬ promise.Ought today {silence} {help, call} := by
  revert today; decide

example {World : Type} (rank : World → ℕ) {w : World} {C A D : Set World}
    (duty : (Ideality.ofRank rank).Ought w C A)
    (permitted : (Ideality.ofRank rank).Permitted w C D) :
    (Ideality.ofRank rank).Ought w (C ∩ D) A :=
  (Ideality.coherent_ofRank rank).ought_inter duty permitted

/-!
# If there is always something better

“The best cases” need not exist. Suppose that you can give any amount to your friend, and that
more is always better. Then no amount is best. Whatever is claimed about all best cases is true,
because there are none. So everything ought to be: that you give much, that you give nothing, and
even the impossible.

In the theorem the cases are the integers, and the smaller number is the better one. With natural
numbers as ranks it cannot happen (`Ideality.total_ofRank_nat`).
-/

example (w : ℤ) (A : Set ℤ) : (Ideality.ofRank (id : ℤ → ℤ)).Ought w Set.univ A :=
  Ideality.ofRank_int_ought w A

/-!
# Must, and cannot

On Saturday no train runs. You ought to help, and you cannot. Is it still a duty? Some say that
**ought implies can**. In this library that is not built in. What is ideal and what is available
are two separate things. The theorem says what the principle amounts to: every duty can be
fulfilled exactly if some ideal case is available.
-/

example {World : Type} {ideal available : Frame World} {w : World} :
    (∀ P, Ought ideal w P → Can available w P) ↔
      ∃ v, ideal.access w v ∧ available.access w v :=
  ought_implies_can_iff

/-- Without a train you cannot help. But the second duty can still be fulfilled. -/
example (today : Saturday) :
    ¬ Can ⟨fun _ v => v ≠ help⟩ today (· = help) ∧
      Can ⟨fun _ v => v ≠ help⟩ today (· = call) :=
  ⟨fun ⟨_, hv, h⟩ => hv h, call, show call ≠ help by decide, rfl⟩

/-!
# It takes two to carry a sofa

So far we have asked what ought to happen. Who can bring it about is another question. Suppose
that you do come, and that you and your friend stand in front of a sofa. Each of you lifts or does
not lift. The sofa goes up only if both lift.

![What you choose is a row, what your friend chooses is a column.](docs/sofa.svg)

The framed row is what you choose if you lift. Your choice fixes the row and not the column. **You
see to it** that something happens if it happens in every case of the row that you have chosen.
The logic of this is called STIT, for “seeing to it that”.
-/

open Stit

inductive Person | you | friend
  deriving DecidableEq, Fintype

open Person

/-- A course of events says who lifts. A choice fixes only what one person does. -/
def sofa : BranchingFrame Unit (Person → Bool) Person where
  traverses _ _ := True
  choice _ a := Setoid.comap (fun h => h.1 a) ⊥

/-- The sofa goes up if both lift. -/
def goesUp (h : sofa.Through ()) : Prop := ∀ a, h.1 a = true

/-- The sofa can go up. -/
example : goesUp ⟨fun _ => true, trivial⟩ := fun _ => rfl

/-- But you never see to it, not even when both of you lift and it goes up. -/
example (h : sofa.Through ()) : ¬ Cstit you h goesUp :=
  fun up => Bool.noConfusion
    (up ⟨fun | you => h.1 you | friend => false, trivial⟩ rfl friend)

/-- If you do not lift, you see to it that the sofa stays where it is. -/
example (h : sofa.Through ()) (rest : h.1 you = false) :
    Cstit you h fun k => ¬ goesUp k :=
  fun _ same hk => Bool.noConfusion (rest.symm.trans (Eq.trans same (hk you)))

/-!
So if the sofa ought to go up, this is not a duty that you can fulfil alone. But alone you can
make sure that it is not fulfilled.

The two of you choose independently: every row meets every column. Then it cannot be that you see
to it that something happens and your friend sees to it that it does not.
-/

theorem independent : Independent sofa () :=
  fun f => ⟨⟨fun a => (f a).1 a, trivial⟩, fun _ => rfl⟩

example {h k : sofa.Through ()} {P : sofa.Through () → Prop} (hP : Cstit you h P) :
    ¬ Cstit friend k fun j => ¬ P j :=
  independent.not_cstit_not (by decide) hP

end DeonticLogicTest.Tour
