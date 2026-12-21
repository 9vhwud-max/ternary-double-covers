import Ternary.FoldEnd

namespace Ternary.VaultEx
open Active Active.Refine Chart Lower Corner SupportCode Active.Refine.Foot.Offset
open Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.HubBox
open scoped Classical
set_option maxHeartbeats 4000000

/-- A partial double cover with no heavy window, even at the stars. -/
def seven : List (Box 5) :=
  [(.one 0,.omitOne 0,.one 1,.one 1,.omitOne 0,()),
    (.one 0,.omitOne 0,.one 2,.one 2,.omitOne 0,()),
    (.omitOne 0,.one 0,.one 1,.one 2,.omitOne 0,()),
    (.omitOne 0,.one 0,.one 2,.one 2,.one 2,()),
    (.omitOne 0,.one 1,.one 1,.omitOne 0,.one 0,()),
    (.one 1,.one 0,.one 2,.one 1,.one 1,()),
    (.one 2,.one 0,.one 2,.one 1,.one 1,())]

def six : List (Box 5) :=
  [(.omitOne 0,.omitOne 1,.one 1,.omitOne 0,.one 1,()),
    (.omitOne 0,.one 2,.one 2,.omitOne 0,.omitOne 2,()),
    (.one 1,.omitOne 0,.omitOne 2,.omitOne 0,.one 1,()),
    (.one 1,.one 1,.omitOne 0,.omitOne 1,.omitOne 0,()),
    (.one 2,.omitOne 0,.omitOne 2,.omitOne 0,.one 2,()),
    (.one 2,.one 2,.omitOne 0,.omitOne 1,.omitOne 0,())]

def raw := Active.Wheel.seed ++ FoldEx.wings ++ seven ++ six
def gap (a : Point 5) := if tally raw a = 0 then 1 else 0
def empty := Active.Wheel.fill gap
abbrev layer := FoldEx.layer

def L := layer (.one 0) raw ++ layer (.omitOne 0) raw ++
  layer (.omitOne 0) empty ++ layer (.omitOne 1) empty ++ layer (.omitOne 2) empty

theorem rawCount (x : Point 5) : tally raw x + 2*gap x = 2 := by
  have f : ∀ a b c d e : Fin 3, tally raw (a,b,c,d,e,()) +
      2*gap (a,b,c,d,e,()) = 2 := by decide +kernel
  exact f x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1

private theorem ltally (s : Side) (A : List (Box 5)) (x : Point 6) :
    tally (layer s A) x = s.hit x.1 * tally A x.2 := by
  change total (layer s A) (fun t => hit t x) = _
  rw [FoldEx.layerSum]
  exact total_scale A (fun t => hit t x.2) (s.hit x.1)

private theorem add (A B : List (Box 6)) (x : Point 6) :
    tally (A++B) x = tally A x + tally B x := by simp [tally]

theorem double : Double L := by
  intro x
  have a := rawCount x.2
  have g : tally empty x.2 = gap x.2 := Active.Wheel.tally_fill _ _
  simp only [L,add,ltally,g]
  rcases (show x.1=0 ∨ x.1=1 ∨ x.1=2 by omega) with e|e|e <;>
    simp [e,Side.hit] <;> omega

def N (c : Window 5) := count raw c
abbrev at5 := FoldEx.at5
abbrev x := FoldEx.x
abbrev arm := FoldEx.arm
abbrev b := FoldEx.b
abbrev c := FoldEx.c

theorem sync (w : Window 5) : count L (at5 w) = N w := by
  have one (A : List (Box 5)) : count (layer (.one 0) A) (at5 w) = count A w := by
    unfold count
    rw [FoldEx.layerSum];apply foldSum;intro t _
    change (1 * vol w t) % 2 = vol w t % 2
    rw [Nat.one_mul]
  have pair (i) (A : List (Box 5)) : count (layer (.omitOne i) A) (at5 w) = 0 := by
    have y := (by decide +kernel : ∀ i, overlap none (.omitOne i) = 2) i
    unfold count
    rw [FoldEx.layerSum]
    refine (foldSum A (b:=fun _ => 0) ?_).trans ((total_const A 0).trans (Nat.zero_mul _))
    intro t _; change overlap none (.omitOne i) * vol w t % 2 = 0;rw [y];omega
  simp only [L,FoldEx.appendCount,one,pair,Nat.add_zero]
  rfl

theorem size : L.length = 281 := by
  have len (s) (A : List (Box 5)) : (layer s A).length = A.length := List.length_map _
  have e : empty.length = 77 := by decide +kernel
  simp only [L,List.length_append,len,e,show raw.length = 25 by rfl]

end Ternary.VaultEx
