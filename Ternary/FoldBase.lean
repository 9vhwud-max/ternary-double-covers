import Ternary.FoldReduce
import Ternary.WheelLines

namespace Ternary.FoldEx
open Active Active.Refine Chart Lower Corner SupportCode Active.Refine.Foot.Offset
open Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.HubBox
open scoped Classical
set_option maxHeartbeats 4000000


/-- The five nonwide common boxes and six binary traces. -/
private def p : Side := .omitOne 0
private def z : Side := .one 0
private def m : Side := .one 1
private def n : Side := .one 2

def wings : List (Box 5) :=
  [(p,p,z,p,z,()),(z,p,p,z,p,()),(p,z,p,p,z,()),(z,p,z,p,p,()),(p,z,p,z,p,())]

def six : List (Box 5) :=
  [(p,p,n,m,m,()),(p,p,n,n,m,()),(p,m,p,m,m,()),
   (p,m,p,n,n,()),(n,p,m,m,p,()),(n,p,n,n,p,())]

def tiles := Active.Wheel.seed ++ wings ++ six
def pad (a : Point 5) := tally tiles a % 2
def gap (a : Point 5) := if tally tiles a = 0 then 1 else 0
def raw := tiles ++ Active.Wheel.fill pad
def empty := Active.Wheel.fill gap
def layer (s : Side) (A : List (Box 5)) : List (Box 6) := A.map (fun t => (s,t))

def L := layer (.one 0) raw ++ layer (.omitOne 0) raw ++
  layer (.omitOne 0) empty ++ layer (.omitOne 1) empty ++ layer (.omitOne 2) empty

theorem tileBound (x : Point 5) : tally tiles x ≤ 2 := by
  have calc5 : ∀ i j k l r : Fin 3, tally tiles (i,j,k,l,r,()) ≤ 2 := by decide +kernel
  exact calc5 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1

theorem rawCount (x : Point 5) : tally raw x = tally tiles x + pad x := by
  rw [←Active.Wheel.tally_fill pad x]
  simp [raw,tally]

theorem layerSum (s : Side) (A : List (Box 5)) (g : Box 6 → Nat) :
    total (layer s A) g = total A (fun t => g (s,t)) := by
  induction A with
  | nil => rfl
  | cons t l ih =>
    change total ((show Box 6 from (s,t))::layer s l) g = _
    rw [total_cons,ih,total_cons]

private theorem ltally (s : Side) (A : List (Box 5)) (x : Point 6) :
    tally (layer s A) x = s.hit x.1 * tally A x.2 := by
  change total (layer s A) (fun t => hit t x) = _
  rw [layerSum]
  exact total_scale A (fun t => hit t x.2) (s.hit x.1)

private theorem add (A B : List (Box 6)) (x : Point 6) :
    tally (A++B) x = tally A x + tally B x := by simp [tally]

theorem double : Double L := by
  intro x
  have a := tileBound x.2
  have g : tally empty x.2 = gap x.2 := Active.Wheel.tally_fill _ _
  simp only [L,add,ltally,rawCount,g]
  unfold pad gap
  rcases (show x.1=0 ∨ x.1=1 ∨ x.1=2 by omega) with e|e|e <;>
    simp [e,Side.hit] <;> split <;> omega

def N (c : Window 5) := count tiles c + mass c pad
def at5 (c : Window 5) : Window 6 := (none,c)
def x := at5 Active.Wheel.origin
def arm (i : Fin 5) (u : Cut) := at5 (Active.Wheel.atCut i u)
def b : Box 6 := (.one 0,.omitOne 2,.omitOne 2,.omitOne 2,.omitOne 2,.omitOne 2,())
def c : Box 6 := (.one 0,.omitOne 1,.omitOne 1,.omitOne 1,.omitOne 1,.omitOne 1,())

theorem appendCount (A B : List (Box 6)) (w : Window 6) :
    count (A++B) w = count A w + count B w := by simp [count,total]

theorem sync (w : Window 5) : count L (at5 w) = N w := by
  have one (A : List (Box 5)) : count (layer (.one 0) A) (at5 w) = count A w := by
    unfold count
    rw [layerSum];apply foldSum;intro t _
    change (1 * vol w t) % 2 = vol w t % 2
    rw [Nat.one_mul]
  have pair (i) (A : List (Box 5)) : count (layer (.omitOne i) A) (at5 w) = 0 := by
    have y := (by decide +kernel : ∀ i, overlap none (.omitOne i) = 2) i
    unfold count
    rw [layerSum]
    refine (foldSum A (b:=fun _ => 0) ?_).trans ((total_const A 0).trans (Nat.zero_mul _))
    intro t _; change overlap none (.omitOne i) * vol w t % 2 = 0;rw [y];omega
  simp only [L,appendCount,one,pair,Nat.add_zero]
  have e : mass w pad = total (Active.Wheel.fill pad) (vol w) := by
    conv => lhs;rw [show pad=tally (Active.Wheel.fill pad) from funext fun y =>
      (Active.Wheel.tally_fill _ y).symm]
    exact mass_tally _ _
  have eq := foldSum (Active.Wheel.fill pad) (a:=oddHit w) (b:=vol w) (fun t mt =>
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le (Active.Wheel.atom pad w t mt).1))
  unfold N raw count
  rw [e,←eq];simp [total]

end Ternary.FoldEx
