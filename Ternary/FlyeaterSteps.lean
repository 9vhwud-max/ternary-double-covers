import Ternary.FlyeaterChoose

/-! Triangular pivots for all allowed pairs with the same order. -/
namespace Ternary.Flyeater
open Lower Chart
set_option maxHeartbeats 3550000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {B : List (Box d)} {V : List (Box (d+1))}
open Treecreeper
variable {X : Path (Fin d)} {j : Fin (d+1)} {u : Cut}
open Broadbill Fernbird
open Weka
variable {i : Fin d} {x : Window d}
open Browncreeper
variable {D Q : List (Box d)} {J K : List (Fin d)} {q r : Nat}
variable {W : List (Window d)} {Y : List (Window (d+1))}
open Hornedowl
variable {b c e k : Nat}
open Mistletoebird
variable {R : Nat → Nat → Prop} {Z : List (Window d)}
/-- In reverse selection order, a pivot for each position surviving
any allowed mix of box and row deletions, with zeros on its tail. -/
inductive Stair (A D : List (Box d)) (W : List (Window d)) (R : Nat → Nat → Prop) :
    List (Fin d) → Prop where
  | nil : Stair A D W R []
  | cons {J : List (Fin d)} {i : Fin d} (step : Ready A D W R J i)
      (tail : Stair A D W R J) : Stair A D W R (i::J)

theorem select (a : R 0 0) (p : Double A)
    (f : ∀ j<r, Fits d A.length D.length W.length j R) :
    ∃ J : List (Fin d), J.Nodup ∧ J.length=r ∧ Stair A D W R J := by
  induction r with
  | zero => exact ⟨[],by simp,rfl,.nil⟩
  | succ r ih =>
    obtain ⟨J,s,y,h⟩ := ih (fun j n => f j (by omega))
    obtain ⟨i,t⟩ := Flyeater.choose a p s (f J.length (by omega))
    exact ⟨i::J,List.nodup_cons.mpr ⟨fresh a t,s⟩,by rw [List.length_cons,y],.cons t h⟩

def Witness (A D Q : List (Box d)) (W : List (Window d)) (K : List (Fin d)) (x : Window d) :=
  x ∉ W ∧ Active.count A x=0 ∧ Active.count D x=0 ∧
  Active.count Q x=0 ∧ Stilts.hits A K x=1

theorem isolate (h : Stair A D W R J) (l : K ⊆ J) (s : K.Nodup) (t : K≠[])
    (v : R Q.length Z.length) : ∃ x ∉ Z, Witness A D Q W K x := by
  induction h with
  | nil =>
    obtain ⟨i,m⟩ := List.exists_mem_of_ne_nil _ t
    exact False.elim (List.not_mem_nil (l m))
  | @cons T i u _ ih =>
    by_cases m : i∈K
    · obtain ⟨x,⟨a,y,b⟩,c,e,g⟩ := u Q Z v
      refine ⟨x,g,c,a.2.1,y,e,Pintail.exactly_one s m a ?_⟩
      intro k n p
      rcases List.mem_cons.mp (l n) with rfl|z
      · rfl
      exact False.elim (b _ z p)
    apply ih
    intro k n
    exact (List.mem_cons.mp (l n)).resolve_left (fun e => m (e ▸ n))

end Ternary.Flyeater
