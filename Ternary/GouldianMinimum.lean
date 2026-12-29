import Ternary.GouldianProjection

/-! An occupied cut in a solid partial double sees at least three occurrences. -/
namespace Ternary.Gouldian
open Lower Chart
set_option maxHeartbeats 4770000
set_option maxRecDepth 4776

open scoped Classical
open Chart.Step CometInd Coucal Ploverling
variable {d k : Nat} {a b c : Box d} {A B C L M : List (Box d)}
variable {s t u : Side} {v : Fin 3} {G : List (Box (d+1))}
open Duskywing
open Nightowl
variable {x y : Option (Fin 3)}

def EvenTails (G : List (Box (d+1))) :=
  ∀ p : Point d, total G (fun b => hit b.2 p)%2=0

theorem tails (h : CometCore.Twice G) (x : Option (Fin 3)) : EvenTails (group G x) :=
  fun p => by simpa [projected,tally,total,Function.comp_def] using row_even h x p

theorem pair_forbidden (h : Solid (d:=d+1) [(s,a),(t,b)])
    (e : EvenTails (d:=d) [(s,a),(t,b)]) (i : port s x=true) (j : port t x=true) : False := by
  have w (p : Point d) : hit a p=hit b p := by
    have g : (hit a p+(hit b p+0))%2=0 := e p
    have := CometCore.hitBit a p
    have := CometCore.hitBit b p
    omega
  rcases same_port i j with rfl|⟨u,r⟩
  · apply h.different (List.Perm.refl _)
    rintro ⟨v,p⟩
    change s.hit v*hit a p=s.hit v*hit b p
    rw [w]
  apply h.no_box (List.Perm.refl _) (u,b)
  rintro ⟨v,p⟩
  change (s.hit v*hit a p+t.hit v*hit b p)%2=u.hit v*hit b p
  rw [w]
  rcases CometCore.hitBit b p with m|m <;> simp [m,r]

theorem minimum (h : CometCore.Twice G) (z : Solid G) (x : Option (Fin 3)) :
    orders G x=0 ∨ 3≤orders G x := by
  have e := tails h x
  have i : Solid (group G x) := z.select _
  have m : ∀ b∈group G x, port b.1 x=true := fun _ w => (List.mem_filter.mp w).2
  unfold orders
  generalize group G x=R at *
  match R with
  | [] => simp
  | [(s,a)] =>
    obtain ⟨p,w⟩ := pin a
    have f : (hit a p+0)%2=0 := e p
    omega
  | [(s,a),(t,b)] =>
    exact False.elim (pair_forbidden (x:=x) i e (m _ (.head _)) (m _ (.tail _ (.head _))))
  | _::_::_::_ => simp

end Ternary.Gouldian
