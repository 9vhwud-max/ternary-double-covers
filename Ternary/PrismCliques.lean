import Ternary.PrismGraph

namespace Ternary.Prism
open Active Active.Refine Chart Lower Corner SupportCode Active.Refine.Foot.Offset
open Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.HubBox
open Purse OuterPay
open scoped Classical
set_option maxHeartbeats 4000000

set_option synthInstance.maxSize 4096
private def db : DecidableEq (Side × Side × Side × Side × Side × Unit) := inferInstance
local instance : DecidableEq (Box 5) := db
private def dw : DecidableEq (Cut × Cut × Cut × Cut × Cut × Unit) := inferInstance
local instance : DecidableEq (Window 5) := dw

abbrev Chord := Fin 5 × Fin 5 × Window 5
abbrev Clan := Fin 5 → Box 5

def clanA (i : Fin 5) : Box 5 :=
  match i.val with
  | 0 => (.omitOne 0,.omitOne 1,.one 1,.omitOne 0,.one 1,())
  | 1 => (.omitOne 0,.one 0,.omitOne 0,.omitOne 0,.one 0,())
  | 2 => (.omitOne 0,.one 2,.one 2,.omitOne 0,.omitOne 2,())
  | 3 => (.one 1,.one 0,.one 2,.one 1,.one 1,())
  | _ => (.one 2,.one 0,.one 2,.one 1,.one 1,())

def tableA : List Chord :=
  [(0,1,some 1,some 0,some 1,some 1,none,()),
   (0,2,some 2,some 2,none,some 2,some 1,()),
   (0,3,some 1,some 0,none,some 1,none,()),
   (0,4,some 2,some 0,none,some 1,none,()),
   (1,2,some 1,none,some 2,some 1,some 0,()),
   (1,2,some 2,none,some 2,some 1,some 0,()),
   (1,3,some 1,some 0,some 2,some 1,none,()),
   (1,3,some 1,none,some 2,some 1,none,()),
   (1,4,some 2,some 0,some 2,some 1,none,()),
   (1,4,some 2,none,some 2,some 1,none,()),
   (2,3,some 1,none,some 2,some 1,some 1,()),
   (2,3,some 1,none,none,some 1,some 1,()),
   (2,4,some 2,none,some 2,some 1,some 1,()),
   (2,4,some 2,none,none,some 1,some 1,()),
   (3,4,none,some 0,some 2,some 1,some 1,()),
   (3,4,none,some 0,some 2,some 1,none,())]

def clanB (i : Fin 5) : Box 5 :=
  match i.val with
  | 0 => (.omitOne 0,.one 0,.omitOne 0,.one 0,.omitOne 0,())
  | 1 => (.omitOne 0,.one 0,.one 1,.one 2,.omitOne 0,())
  | 2 => (.omitOne 0,.one 0,.one 2,.one 2,.one 2,())
  | 3 => (.one 1,.one 1,.omitOne 0,.omitOne 1,.omitOne 0,())
  | _ => (.one 2,.one 2,.omitOne 0,.omitOne 1,.omitOne 0,())

def tableB : List Chord :=
  [(0,1,some 1,some 0,some 1,none,some 2,()),
   (0,1,some 1,none,some 1,none,some 1,()),
   (0,2,some 1,some 0,some 2,none,some 2,()),
   (0,2,some 1,none,some 2,none,some 2,()),
   (0,3,some 1,none,some 1,some 0,some 1,()),
   (0,3,some 1,none,some 1,some 0,some 2,()),
   (0,4,some 2,none,some 1,some 0,some 1,()),
   (0,4,some 2,none,some 1,some 0,some 2,()),
   (1,2,some 1,some 0,none,some 2,some 2,()),
   (1,2,some 1,some 0,none,none,some 2,()),
   (1,3,some 1,none,some 1,some 2,some 2,()),
   (1,4,some 2,none,some 1,some 2,some 1,()),
   (2,3,some 1,none,some 2,some 2,some 2,()),
   (2,4,some 2,none,some 2,some 2,some 2,())]

def valid (b : Clan) (e : Chord) := decide
  (b e.1 ≠ b e.2.1 ∧ oddHit e.2.2 (b e.1) = 1 ∧ oddHit e.2.2 (b e.2.1) = 1 ∧
    VaultEx.N e.2.2 = 2 ∧ total VaultEx.raw (vol e.2.2) % 4 = 0)

theorem validTrue {b : Clan} {e : Chord} (h : valid b e = true) :
    b e.1 ≠ b e.2.1 ∧ oddHit e.2.2 (b e.1) = 1 ∧ oddHit e.2.2 (b e.2.1) = 1 ∧
    VaultEx.N e.2.2 = 2 ∧ total VaultEx.raw (vol e.2.2) % 4 = 0 :=
  of_decide_eq_true h

theorem cert :
    (∀ i, clanA i ∈ VaultEx.raw) ∧ (∀ i, clanB i ∈ VaultEx.raw) ∧
    tableA.all (valid clanA) = true ∧ tableB.all (valid clanB) = true ∧
    ((tableA ++ tableB).map fun t => t.2.2).Nodup := by decide +kernel

def shade (c : Fin 5 → Fin 3) (e : Chord) := if c e.1 = c e.2.1 then 1 else 0

theorem palette (c : Fin 5 → Fin 3) :
    3 ≤ total tableA (shade c) ∧ 2 ≤ total tableB (shade c) := by
  let key := fun (p q r s t : Fin 3) (i : Fin 5) =>
    match i.val with
    | 0 => p
    | 1 => q
    | 2 => r
    | 3 => s
    | _ => t
  have z : ∀ p q r s t, 3 ≤ total tableA (shade (key p q r s t)) ∧
      2 ≤ total tableB (shade (key p q r s t)) := by decide +kernel
  have e : c = key (c 0) (c 1) (c 2) (c 3) (c 4) := by
    funext i
    rcases (by omega : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4) with h|h|h|h|h <;> subst i <;> rfl
  rw [e];exact z _ _ _ _ _

end Ternary.Prism
