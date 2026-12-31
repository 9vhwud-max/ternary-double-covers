import Ternary.BraidSplitRadix

/-! A local digit and a single child move record the entire increment. -/
namespace Ternary.BraidSplit
open Cycle Lift
set_option maxHeartbeats 9740000
set_option maxRecDepth 9746

open ForkBoard (Floor tensor)
open ForkSeat (Seat)
open GrovePath (Entry Sound Move)
open GroveStage (Short Aligned)
open GroveBulk (Portal)
open BraidLine (attach)
open BraidSites (Small combine)
open BraidPly (Family more expand)
open BraidHold (tree)
variable {k F A N h i j t d a b u v w : Nat} {X Y : Family}
open BraidDeep (Meter goes Rise Decoder Sync)
variable {S : Meter X} {T : Meter Y} {x y z : X.board.Key}
open BraidCover (Cert Limits)
def Band (j v b : Nat) := (v=0 ∧ b=0) ∨ b<j*v

def Trace (T : Meter Y) (k F j d a b : Nat) :=
  ∃ y w : Y.board.Key, ∃ u v r t, Rise T y w u v r ∧
    t<F ∧ d=t+F*u ∧ a=t+k*v ∧ Band j v b

theorem first (T : Meter Y) (k : Nat) (m : t<F) :
    Trace T k F 0 t t 0 := by
  obtain ⟨y,_⟩ := List.exists_mem_of_length_pos (GroveRule.nonempty Y.board)
  exact ⟨y,y,0,0,0,t,BraidDeep.idle T y,m,by simp,by simp,.inl ⟨rfl,rfl⟩⟩

theorem widen (p : Trace T k F j d a b) : Trace T k F (j+1) d a b := by
  obtain ⟨y,w,u,v,r,t,l,m,n,g,q⟩ := p
  refine ⟨y,w,u,v,r,t,l,m,n,g,?_⟩
  rcases q with e|e
  · exact .inl e
  exact .inr (Nat.lt_of_lt_of_le e (Nat.mul_le_mul_right _ (Nat.le_succ j)))

end Ternary.BraidSplit
