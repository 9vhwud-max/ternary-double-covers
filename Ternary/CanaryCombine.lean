import Ternary.CanaryBandZeroK

/-! Exclude any perfect axis. -/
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
theorem leader4 : group keep key4 0 73=true := by
  have a := combine key4 1 1 2 hit4a hit4b rfl
  have b := combine key4 2 3 5 a hit4c rfl
  exact combine key4 5 68 73 b hit4d rfl

theorem leader5 : group keep key5 0 73=true :=
  combine key5 1 72 73 hit5a hit5b rfl

theorem leaders (x : Seat) (e : x∈seeds) : group keep x 0 73=true := by
  simp only [seeds,List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact leader0
  · exact leader1
  · exact leader2
  · exact leader3
  · exact leader4
  · exact leader5
  exact hit6a

theorem no_perfect (h : Thin L) (v : ¬Level L) : False := by
  obtain ⟨s,i,j,k,l,f,t⟩ := perfect (f:=keep) h v leaders
  exact no_leaves h.double f t

end Ternary.Canary
