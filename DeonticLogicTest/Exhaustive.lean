/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import DeonticLogic
import Mathlib.Data.Fintype.Pi

/-! Exhaustive checks on all small frames, rankings and selection functions, with all sets of
worlds. -/

namespace DeonticLogicTest.Exhaustive

open ModalLogic ModalLogic.Counterfactual DeonticLogic

/-! ### Sets of worlds -/

/-- The set of worlds at which `f` is `true`. -/
def set {n : ℕ} (f : Fin n → Bool) : Set (Fin n) := {w | f w = true}

instance {n : ℕ} (f : Fin n → Bool) (w : Fin n) : Decidable (w ∈ set f) :=
  inferInstanceAs (Decidable (f w = true))

/-- Every set of worlds is of this form. So the instances below decide statements about all sets. -/
theorem forall_set {n : ℕ} {p : Set (Fin n) → Prop} : (∀ C, p C) ↔ ∀ f, p (set f) := by
  classical
  refine ⟨fun h f => h _, fun h C => ?_⟩
  convert h fun w => decide (w ∈ C)
  ext w
  simp [set]

instance {n : ℕ} {p : Set (Fin n) → Prop} [∀ f, Decidable (p (set f))] : Decidable (∀ C, p C) :=
  decidable_of_iff _ forall_set.symm

/-! ### Monadic obligation -/

/-- The frame on `Fin n` whose accessibility is given by the bits of a number. -/
def frame (n code : ℕ) : Frame (Fin n) := ⟨fun w v => code.testBit (w.val * n + v.val) = true⟩

instance (n code : ℕ) : DecidableRel (frame n code).access :=
  fun w v => inferInstanceAs (Decidable (code.testBit (w.val * n + v.val) = true))

instance {n : ℕ} (F : Frame (Fin n)) [DecidableRel F.access] (w : Fin n) (P : Fin n → Prop)
    [DecidablePred P] : Decidable (Ought F w P) :=
  inferInstanceAs (Decidable (∀ v, F.access w v → P v))

instance {n : ℕ} (F : Frame (Fin n)) [DecidableRel F.access] (w : Fin n) (P : Fin n → Prop)
    [DecidablePred P] : Decidable (Can F w P) :=
  inferInstanceAs (Decidable (∃ v, F.access w v ∧ P v))

/-- On all 16 frames with two worlds: no conflict of duties at a world exactly if it has an ideal
alternative, and "can" is the dual of "ought" for the same frame. -/
example : ∀ c : Fin 16, ∀ w : Fin 2,
    ((∀ P : Fin 2 → Bool, ¬ (Ought (frame 2 c) w (P · = true) ∧
      Ought (frame 2 c) w fun v => ¬ P v = true)) ↔ ∃ v, (frame 2 c).access w v) ∧
    ∀ P : Fin 2 → Bool, Can (frame 2 c) w (P · = true) ↔
      ¬ Ought (frame 2 c) w fun v => ¬ P v = true := by decide +kernel

/-- For all pairs of an ideal and an available frame with two worlds, ought implies can exactly if
an ideal alternative is available. -/
example : ∀ i a : Fin 16, ∀ w : Fin 2,
    (∀ P : Fin 2 → Bool, Ought (frame 2 i) w (P · = true) → Can (frame 2 a) w (P · = true)) ↔
      ∃ v, (frame 2 i).access w v ∧ (frame 2 a).access w v := by decide +kernel

/-! ### Conditional obligation with a ranking -/

section Decide

variable {n : ℕ} (I : Ideality (Fin n)) (w : Fin n) (C A : Set (Fin n))

instance [DecidablePred (· ∈ I.select w C)] [DecidablePred (· ∈ A)] : Decidable (I.Ought w C A) :=
  inferInstanceAs (Decidable (∀ v, v ∈ I.select w C → v ∈ A))

instance [DecidablePred (· ∈ I.select w C)] [DecidablePred (· ∈ A)] :
    Decidable (I.Permitted w C A) :=
  inferInstanceAs (Decidable (¬ ∀ v, v ∈ I.select w C → ¬ v ∈ A))

instance (rank : Fin n → ℕ) [DecidablePred (· ∈ C)] :
    DecidablePred (· ∈ (Ideality.ofRank rank).select w C) :=
  fun _ => decidable_of_iff _ Ideality.mem_select_ofRank.symm

instance (F : Frame (Fin n)) [DecidableRel F.access] [DecidablePred (· ∈ C)] :
    DecidablePred (· ∈ (Ideality.ofFrame F).select w C) :=
  fun v => inferInstanceAs (Decidable (F.access w v ∧ v ∈ C))

end Decide

/-- The ranking of three worlds by the digits of a number in base three. Every ranking of three
worlds has the same order as one of the 27 with `code < 27`. -/
def ranks (code : ℕ) (w : Fin 3) : ℕ := code / 3 ^ w.val % 3

/- The clause without selection: `O(A | C)` holds exactly if `C` is empty or some world in `C` is an
`A`-world together with every world in `C` that is at least as ideal. Permission: some `A`-world in
`C` is at least as ideal as every world in `C`. An obligation without exceptions is a strict
implication. -/
#guard (List.range 27).all fun k =>
  let r := ranks k
  let I := Ideality.ofRank r
  decide (∀ f g : Fin 3 → Bool,
    (I.Ought 0 (set f) (set g) ↔ (∀ v, v ∉ set f) ∨
      ∃ v, v ∈ set f ∧ ∀ u, u ∈ set f → r u ≤ r v → u ∈ set g) ∧
    (I.Permitted 0 (set f) (set g) ↔
      ∃ v, v ∈ set f ∧ v ∈ set g ∧ ∀ u, u ∈ set f → r v ≤ r u) ∧
    ((∀ h : Fin 3 → Bool, (∃ v, v ∈ set f ∩ set h) → I.Ought 0 (set f ∩ set h) (set g)) ↔
      ∀ v, v ∈ set f → v ∈ set g))

/-- For the standard of a frame, on all 16 frames with two worlds, `O(A | C)` is `O(C → A)`, and
every obligation survives every strengthening. -/
example : ∀ c : Fin 16, ∀ w : Fin 2, ∀ f g : Fin 2 → Bool,
    ((Ideality.ofFrame (frame 2 c)).Ought w (set f) (set g) ↔
      Ought (frame 2 c) w fun v => v ∈ set f → v ∈ set g) ∧
    ((Ideality.ofFrame (frame 2 c)).Ought w (set f) (set g) →
      ∀ h : Fin 2 → Bool, (Ideality.ofFrame (frame 2 c)).Ought w (set f ∩ set h) (set g)) := by
  decide +kernel

/-! ### Choice coherence -/

/-- The standard given by a table: for the context with the bits of `c`, the worlds with the bits of
`table c` are the most ideal ones. -/
def ofTable {n : ℕ} (table : ℕ → ℕ) : Ideality (Fin n) :=
  ⟨fun _ C => {v | ∃ c : Fin (2 ^ n), (∀ u : Fin n, u ∈ C ↔ c.val.testBit u.val = true) ∧
    (table c).testBit v.val = true}⟩

instance {n : ℕ} (table : ℕ → ℕ) (w : Fin n) (C : Set (Fin n)) [DecidablePred (· ∈ C)] :
    DecidablePred (· ∈ (ofTable table).select w C) := fun v => inferInstanceAs (Decidable
  (∃ c : Fin (2 ^ n), (∀ u : Fin n, u ∈ C ↔ c.val.testBit u.val = true) ∧
    (table c).testBit v.val = true))

instance {n : ℕ} (table : ℕ → ℕ) : Decidable (ofTable (n := n) table).Coherent :=
  decidable_of_iff (∀ (w : Fin n) (f g : Fin n → Bool),
      (∃ v, v ∈ (ofTable table).select w (set f) ∩ set g) →
        ∀ v, v ∈ (ofTable table).select w (set f ∩ set g) → v ∈ (ofTable table).select w (set f)) <|
    forall_congr' fun _ => ⟨fun h => forall_set.mpr fun f => forall_set.mpr (h f),
      fun h f g => h (set f) (set g)⟩

instance {n : ℕ} (table : ℕ → ℕ) : Decidable (ofTable (n := n) table).Total :=
  decidable_of_iff (∀ (w : Fin n) (f : Fin n → Bool), (∃ v, v ∈ set f) →
      ∃ v, v ∈ (ofTable table).select w (set f)) <|
    forall_congr' fun _ => ⟨fun h => forall_set.mpr h, fun h f => h (set f)⟩

/-- Whatever is permitted in a context can be added to it without losing obligations. -/
def Strengthening (I : Ideality (Fin 2)) : Prop :=
  ∀ (w : Fin 2) (f g h : Fin 2 → Bool), I.Ought w (set f) (set g) → I.Permitted w (set f) (set h) →
    I.Ought w (set f ∩ set h) (set g)

set_option synthInstance.maxSize 256 in
instance (table : ℕ → ℕ) : Decidable (Strengthening (ofTable table)) :=
  inferInstanceAs (Decidable (∀ (w : Fin 2) (f g h : Fin 2 → Bool),
    (ofTable table).Ought w (set f) (set g) → (ofTable table).Permitted w (set f) (set h) →
      (ofTable table).Ought w (set f ∩ set h) (set g)))

/-- The tables for two worlds, by the digits of a number below 256. -/
def table₂ (code c : ℕ) : ℕ := code / 4 ^ c % 4

/- For all 256 selection functions on two worlds, coherence is exactly the law of restricted
strengthening. It fails for some of them. -/
#guard (List.range 256).all fun k =>
  decide ((ofTable (n := 2) (table₂ k)).Coherent ↔ Strengthening (ofTable (table₂ k)))
#guard (List.range 256).any fun k => !decide (ofTable (n := 2) (table₂ k)).Coherent

/-- The 189 selection functions on three worlds that select something from every nonempty context,
and nothing outside it: three choices for each pair of worlds and seven for all three. -/
def tables₃ : List (ℕ → ℕ) := do
  let a ← [1, 2, 3]
  let b ← [1, 4, 5]
  let c ← [2, 4, 6]
  let d ← [1, 2, 3, 4, 5, 6, 7]
  return ([0, 1, 2, a, 4, b, c, d].getD · 0)

/-- Is this the selection of the least worlds in some ranking? -/
def ranked (table : ℕ → ℕ) : Bool := (List.range 27).any fun k =>
  decide (∀ (f : Fin 3 → Bool) (v : Fin 3), v ∈ (ofTable table).select 0 (set f) ↔
    v ∈ (Ideality.ofRank (ranks k)).select 0 (set f))

/- They are total. The rankings give 13 of them, one for each way to order three worlds with ties,
and all of these are coherent. The converse fails: 45 are coherent. -/
#guard tables₃.length = 189 && tables₃.all fun t => decide (ofTable (n := 3) t).Total &&
  (!ranked t || decide (ofTable (n := 3) t).Coherent)
#guard tables₃.countP ranked = 13
#guard tables₃.countP (fun t => decide (ofTable (n := 3) t).Coherent) = 45

/-- A selection that finds nothing in a nonempty context is not total. -/
example : ¬ (ofTable (n := 2) fun c => if c = 3 then 0 else c).Total ∧
    (ofTable (n := 2) id).Total := by decide +kernel

/-! ### Agency -/

open Stit

/-- One moment and four histories. The agent `true` chooses the value of `f`, the agent `false` the
value of `g`. -/
def choices (f g : Fin 4 → Bool) : BranchingFrame Unit (Fin 4) Bool where
  traverses _ _ := True
  choice _ a := Setoid.comap (fun h => cond a (f h.1) (g h.1)) ⊥

/-- A history of this frame. -/
abbrev at' (f g : Fin 4 → Bool) (h : Fin 4) : (choices f g).Through () := ⟨h, trivial⟩

instance (f g : Fin 4 → Bool) (a : Bool) (h : Fin 4) (P : (choices f g).Through () → Prop)
    [DecidablePred P] : Decidable (Cstit a (at' f g h) P) :=
  decidable_of_iff (∀ k : Fin 4, cond a (f h) (g h) = cond a (f k) (g k) → P (at' f g k))
    ⟨fun H k hk => H k.1 hk, fun H k hk => H (at' f g k) hk⟩

/- For all choices of two agents over four histories: the agents are independent exactly if they can
never see to opposite things, and this is the case exactly if every choice of one is compatible with
every choice of the other. -/
#guard (List.range 256).all fun k =>
  let f := fun w : Fin 4 => k.testBit w
  let g := fun w : Fin 4 => k.testBit (w + 4)
  decide (∀ h k : Fin 4, ∃ j : Fin 4, f h = f j ∧ g k = g j) ==
    decide (∀ (h k : Fin 4) (P : Fin 4 → Bool), Cstit true (at' f g h) (fun j => P j.1 = true) →
      ¬ Cstit false (at' f g k) fun j => ¬ P j.1 = true)

/-- The condition in this check is `Independent`. -/
example (f g : Fin 4 → Bool) : Independent (choices f g) () ↔
    ∀ h k : Fin 4, ∃ j : Fin 4, f h = f j ∧ g k = g j := by
  constructor
  · intro H h k
    obtain ⟨j, hj⟩ := H fun a => at' f g (cond a h k)
    exact ⟨j.1, hj true, hj false⟩
  · intro H c
    obtain ⟨j, h₁, h₂⟩ := H (c true).1 (c false).1
    exact ⟨at' f g j, by rintro (_ | _); exacts [h₂, h₁]⟩

end DeonticLogicTest.Exhaustive
