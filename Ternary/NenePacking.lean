import Ternary.NeneRows

/-! A matching by 69 dominoes on the prefixes. -/
namespace Ternary.Nene
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow
variable {P : List (Box 3)} {V : List (List (Box 3))}
open Fruitcrow
private def s0 := Side.one 0
private def s1 := Side.one 1
private def s2 := Side.one 2
private def p0 := Side.omitOne 0
private def p1 := Side.omitOne 1
private def p2 := Side.omitOne 2

/-- For each suffix point, pair the remaining prefix points along a line. -/
def records : List (Box 3 × List (Box 2)) :=
  [((s0,s0,s0,()), [(p1,s1,()),
     (s2,p1,())]),
   ((s0,s0,s1,()), [(s1,p2,()),
     (p0,s2,()),
     (s2,p2,())]),
   ((s0,s0,s2,()), [(p0,s1,()),
     (s1,p1,())]),
   ((s0,s1,s0,()), [(p0,s1,()),
     (s2,p1,())]),
   ((s0,s1,s1,()), [(p1,s0,()),
     (s2,p0,())]),
   ((s0,s1,s2,()), []),
   ((s0,s2,s0,()), [(s1,p2,()),
     (p0,s2,()),
     (s2,p2,())]),
   ((s0,s2,s1,()), [(s1,p2,()),
     (p0,s2,()),
     (s2,p2,())]),
   ((s0,s2,s2,()), [(p2,s2,()),
     (s1,p2,())]),
   ((s1,s0,s0,()), [(s1,p2,()),
     (p0,s2,()),
     (s2,p2,())]),
   ((s1,s0,s1,()), [(s1,p2,()),
     (p0,s2,()),
     (s2,p2,())]),
   ((s1,s0,s2,()), [(s0,p2,()),
     (p2,s2,()),
     (s1,p2,())]),
   ((s1,s1,s0,()), [(s0,p2,()),
     (p1,s2,()),
     (s2,p2,())]),
   ((s1,s1,s1,()), [(p2,s0,()),
     (s0,p0,())]),
   ((s1,s1,s2,()), [(p1,s0,()),
     (s0,p0,())]),
   ((s1,s2,s0,()), [(s1,p2,()),
     (p0,s2,()),
     (s2,p2,())]),
   ((s1,s2,s1,()), [(s1,p2,()),
     (p0,s2,()),
     (s2,p2,())]),
   ((s1,s2,s2,()), [(s0,p2,()),
     (p2,s2,()),
     (s1,p2,())]),
   ((s2,s0,s0,()), [(s1,p2,()),
     (p0,s2,()),
     (s2,p2,())]),
   ((s2,s0,s1,()), [(s1,p2,()),
     (p0,s2,()),
     (s2,p2,())]),
   ((s2,s0,s2,()), [(s0,p2,()),
     (p2,s2,()),
     (s1,p2,())]),
   ((s2,s1,s0,()), [(s0,p2,()),
     (p1,s2,()),
     (s2,p2,())]),
   ((s2,s1,s1,()), [(s0,p2,()),
     (p1,s2,()),
     (s2,p2,())]),
   ((s2,s1,s2,()), [(p2,s2,()),
     (s0,p2,())]),
   ((s2,s2,s0,()), [(s1,p2,()),
     (p0,s2,()),
     (s2,p2,())]),
   ((s2,s2,s1,()), [(s1,p2,()),
     (p0,s2,()),
     (s2,p2,())]),
   ((s2,s2,s2,()), [(p0,s2,()),
     (s1,p2,())])]

def filler : List (Box 5) := records.flatMap (fun r => product r.2 [r.1])

theorem dominoes : filler.length=69 ∧ crop none (crop none filler)=[] :=
  by decide +kernel

theorem mixed : Mixed ordinary filler := Drongo.checked (by decide +kernel)

end Ternary.Nene
