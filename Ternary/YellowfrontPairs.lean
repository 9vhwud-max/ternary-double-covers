import Ternary.BlackbunPartition

/-! The joint representation and its disjoint alternative both admit six masks. -/
namespace Ternary.Yellowfront
open Lower Chart
set_option maxHeartbeats 4870000
set_option maxRecDepth 4876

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

variable {l' m' : Box (d+1)}

theorem meet_first (h : CometCore.Twice (triad [l,m] [n,r] [l',m']))
    (v : Solid (triad [l,m] [n,r] [l',m'])) (j : live l m) :
    Pay (triad [l,m] [n,r] [l',m']) 6 := by
  obtain ⟨i,s,t,z,a,b,g,w,u,v,e⟩ := forced h v j
  rcases e with ⟨x,y⟩|⟨x,y⟩
  · apply Blackbun.partition i (fun v => (head_row v).2) u v
    intro k j p
    rw [at_point,w.mass,x.mass,y.mass,Nat.add_comm ((Side.omitOne 1).hit k*_)]
  · apply Blackbun.partition i (fun v => (head_row v).1) u v
    intro k j p
    rw [at_point,w.mass,x.mass,y.mass]

theorem three_pairs {a b c f g e : Box d} (h : CometCore.Twice (triad [a,b] [c,f] [g,e]))
    (v : Solid (triad [a,b] [c,f] [g,e])) :
    Pay (triad [a,b] [c,f] [g,e]) 6 := by
  by_cases r : live a b
  · cases d with
    | zero => exact False.elim ((first_solid v).different (.refl _) (by intro;rfl))
    | succ d => exact meet_first h v r
  exact Yellowcrown.disjoint h rfl rfl r

theorem variable_head (h : CometCore.Twice G) (z : Solid G) (e : G.length=6)
    (n : ¬Fixed G) : Pay G 6 := by
  apply Classical.byContradiction
  intro r
  obtain ⟨p,q⟩ := must_pairs h z e n r
  obtain ⟨a,b,c,u,v,w,f⟩ := pairs_of_four p q
  exact r (pay_perm f.symm (three_pairs (twice_move h f) (z.perm f)))

end Ternary.Yellowfront
