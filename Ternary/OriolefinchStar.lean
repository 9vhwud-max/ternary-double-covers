import Ternary.OriolefinchFour

/-! A star cut of order at most four is a physical partial double after projection. -/
namespace Ternary.Oriolefinch
open Lower Chart
set_option maxHeartbeats 4880000
set_option maxRecDepth 4886

open scoped Classical
open Chart.Step CometInd Coucal Ploverling
variable {d k : Nat} {a b c : Box d} {A B C L M : List (Box d)}
variable {s t u : Side} {v : Fin 3} {G : List (Box (d+1))}
open Duskywing
open Nightowl
variable {x y : Option (Fin 3)}
open Gouldian Active
open Parrotfinch
open Jackalhawk
open Crestedhawk
open Yellowcrown
variable {i : Fin (d+1)} {l m n r : Box (d+1)}

open Tuftbill
variable {w : Side} {f : Box d}
open Leaflove
open Halfcollar
open Rivertern
open Blackbun
open Yellowfront

theorem match_head (p : port s none=true) (q : port t none=true)
    (a : port u none=true) (b : port w none=true) :
    s=t ∨ s=u ∨ s=w ∨ t=u ∨ t=w ∨ u=w := by
  cases s <;> cases t <;> cases u <;> cases w <;> try contradiction
  rename_i i j k l
  revert i j k l
  decide +kernel

theorem repeated (p : port l.1 none=true) (q : port m.1 none=true)
    (a : port n.1 none=true) (b : port r.1 none=true) :
    ∃ x y z w : Box (d+1), List.Perm [l,m,n,r] [x,y,z,w] ∧ x.1=y.1 := by
  have i : List.Perm [l,m,n,r] [l,n,m,r] := (List.Perm.swap _ _ _).cons _
  have j : List.Perm [l,m,n,r] [l,r,n,m] :=
    i.trans ((((List.Perm.swap _ _ _).cons _).trans (List.Perm.swap _ _ _)).cons _)
  have k : List.Perm [l,m,n,r] [m,l,n,r] := .swap _ _ _
  have g : List.Perm [m,l,n,r] [m,n,l,r] := (List.Perm.swap _ _ _).cons _
  have t : List.Perm [m,l,n,r] [m,r,n,l] :=
    g.trans ((((List.Perm.swap _ _ _).cons _).trans (List.Perm.swap _ _ _)).cons _)
  rcases match_head p q a b with h|h|h|h|h|h
  · exact ⟨l,m,n,r,.refl _,h⟩
  · exact ⟨l,n,m,r,i,h⟩
  · exact ⟨l,r,n,m,j,h⟩
  · exact ⟨m,n,l,r,k.trans g,h⟩
  · exact ⟨m,r,n,l,k.trans t,h⟩
  exact ⟨n,r,l,m, List.perm_append_comm (l₁:=[l,m]) (l₂:=[n,r]),h⟩

theorem small_even (k : Solid G) (e : EvenTails G) (p : ∀ b∈G, port b.1 none=true)
    (q : G.length≤4) (y : Point d) : total G (fun b => hit b.2 y)≤2 := by
  have g := e y
  by_cases f : G.length≤3
  · have w := total_le G (fun b => hit b.2 y) (fun _ => 1)
      (fun b _ => hit_small _ _)
    rw [total_const] at w
    omega
  match G with
  | [l,m,n,r] =>
    obtain ⟨x,v,z,w,t,a⟩ := repeated (p l (by simp)) (p m (by simp)) (p n (by simp)) (p r (by simp))
    have ev : EvenTails (d:=d) [x,v,z,w] := by
      intro b
      rw [←total_perm t]
      exact e b
    have j (b) (i : b∈[x,v,z,w]) : port b.1 none=true := p _ (t.mem_iff.mpr i)
    have h := ordered_four (k.perm t) ev (j x (by simp)) (j v (by simp)) (j z (by simp)) (j w (by simp)) a y
    rw [total_perm t]
    change hit x.2 y+(hit v.2 y+(hit z.2 y+(hit w.2 y+0)))≤2
    omega
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at f q

theorem star_twice (h : CometCore.Twice G) (z : Solid G) (m : orders G none≤4) :
    CometCore.Twice (projected G none) := by
  intro p
  have e : tally (projected G none) p≤2 := by
    simpa [tally,projected,total,Function.comp_def] using
      small_even (G:=group G none) (z.select _) (tails h none)
        (fun _ u => (List.mem_filter.mp u).2) m p
  have := row_even h none p
  omega

end Ternary.Oriolefinch
