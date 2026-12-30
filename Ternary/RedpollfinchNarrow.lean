import Ternary.BrushtailPrice

/-! The extra charge at a five-member section. -/
namespace Ternary.Redpollfinch
open Lower Chart
set_option maxHeartbeats 5590000
set_option maxRecDepth 5596

open Meadowlark Copperbird
open Joint hiding row
variable {d : Nat} {A L : List (Box d)} {B : List (Box (d+1))}
open Xenicus
open Sapayoa
open Brushtail

theorem witness (u : 0<C L d) : ∃ x∈L, pairs x=d := by
  induction L with
  | nil => simp [C,total] at u
  | cons x L ih =>
    by_cases e : pairs x=d
    · exact ⟨x,List.mem_cons_self,e⟩
    have q : 0<C L d := by simpa [C,total_cons,e] using u
    obtain ⟨y,m,t⟩ := ih q
    exact ⟨y,List.mem_cons_of_mem _ m,t⟩

theorem wide {L : List (Box 3)} (h : StarLit L) (u : 0<C L 3) (i : Fin 3) :
    17≤width L i := by
  obtain ⟨x,m,t⟩ := witness u
  exact full_width (b:=5) (k:=1) (fun _ => two) rigid_two (by decide) h m t i

theorem thin {L : List (Box 3)} (h : StarLit L) {i : Fin 3} (w : width L i=17) :
    ∃ v, (restrictList L i v).length=5 := by
  rw [width_sum,sum3] at w
  have u (v) := two (letters h i v)
  have a := u 0
  have b := u 1
  have c := u 2
  by_cases p : (restrictList L i 0).length=5
  · exact ⟨0,p⟩
  by_cases q : (restrictList L i 1).length=5
  · exact ⟨1,q⟩
  exact ⟨2,by omega⟩

theorem cheap {L : List (Box 2)} (h : StarLit L) :
    2*C L 2+6+4*(if L.length=5 then 1 else 0)≤2*L.length+C L 0 := by
  have := square_loss h
  split
  · next e => have := two_fixed h e; omega
  omega

end Ternary.Redpollfinch
