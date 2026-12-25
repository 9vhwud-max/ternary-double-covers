import Ternary.CanarySeparate

/-! Exclude the level branch. -/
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
theorem clearAll {n : Nat} (e : n=3 ∨ n=5) (h : (x,y)∈options n) : Clear n x y := by
  rcases e with rfl|rfl
  · change (x,y)∈[(key4,key4),(key4,mate)] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact equalAll
    exact unequalAll
  · change (x,y)∈[(key4,key5),(key4,bend),(key4,fork),(key5,key5),(key5,bend)] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact by_all small0
    · exact by_all small1
    · exact by_all small2
    · exact bothAll
    exact by_all small3

theorem no_uniform (h : Thin L) (v : Level L) : False := by
  obtain ⟨s,i,j,k,l,x,y,z,u,b⟩ := summit h v
  have d := ridge h v u b
  have mem := key_ok d.1 u.first u.second (top_two h v u b)
  obtain ⟨F,c,t⟩ := clearAll d.1 mem z
  exact no_level u.hit (choice h u.fr (pick_level h v u.fr)) d u.third c t

end Ternary.Canary
