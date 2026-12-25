import Ternary.CanaryRidge

/-! Two possible pairs for the split and five for the concentrated line. -/
namespace Ternary.Canary
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
open Albatross (label labelled card1 card2 price Join bound totalOK rest actual outside inside
  focus second_frame)
open Spruce (Rib)
open Zinc (Five Keeps)
open Finch (pairs5 triples5 edgeList faceList count12 count23)
variable {L : List (Box 5)} {s i j k l : Fin 5}
variable {p q x y z : Seat}
def mate : Seat := ⟨2,⟨0,0,0,0,0,4,0,0,4,0⟩⟩
def bend : Seat := ⟨4,⟨0,0,3,0,0,0,0,0,0,0⟩⟩
def fork : Seat := ⟨4,⟨3,0,0,0,0,0,0,0,0,0⟩⟩

def options (n : Nat) : List (Seat × Seat) :=
  if n=3 then [(key4,key4),(key4,mate)] else
    [(key4,key5),(key4,bend),(key4,fork),(key5,key5),(key5,bend)]

def keyTest (n : Nat) := bank.all fun x => bank.all fun y =>
  !leading n x y || (options n).any fun e => alike x e.1 && alike y e.2

set_option maxHeartbeats 95000000 in
theorem three_keys : keyTest 3=true := by decide +kernel

set_option maxHeartbeats 95000000 in
theorem five_keys : keyTest 5=true := by decide +kernel

theorem key_ok {n : Nat} (e : n=3 ∨ n=5) (a : x∈bank) (b : y∈bank)
    (t : leading n x y=true) : (x,y)∈options n := by
  have z : keyTest n=true := by rcases e with rfl | rfl; exact three_keys; exact five_keys
  have g := List.all_eq_true.mp (List.all_eq_true.mp z x a) y b
  simp only [t,Bool.not_true,Bool.false_or,List.any_eq_true,alike_iff,Bool.and_eq_true] at g
  obtain ⟨⟨u,v⟩,m,rfl,rfl⟩ := g
  exact m

end Ternary.Canary
