import Ternary.CitrilfinchFrontier

/-! Split the completed list by the actual loss of a pair position before applying the chart. -/
namespace Ternary.Kiwi
open Lower Chart
set_option maxHeartbeats 4750000
set_option maxRecDepth 4756

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Scaup
open Active.Refine.Foot.Offset.Carrier
open Weka Cisticola Forktail Stoneturner Saltator Frogmouth
variable {d : Nat} {x y : Window d} {a b c : Box d} {L A B : List (Box d)}
variable {s t : Side} {u : Cut} {k : Nat}
open Chart.Step Mangotree Duskywing Coppersmith Crestedlark Turnstone
open Redhead
open Velvetwing
open Mountainjay
open Pochard
open Redshank
open Heronbill
variable {M : List (Box d)}
open Quailthrush
open Ploverling
variable {C N : List (Box d)}
open Coucal
open Barnowl
open Whitecap
open Longclaw
open Weaverbird
open Waterpipit
open Beecreeper
open Treefinch
open Honeyguide
open Sunangel
open Wryneck
open Orangechat
variable {i : Fin (d+1)} {v : Fin 3}

open Roughleg

open Bluegill

open Citrilfinch

structure Trace (L : List (Box d)) (b : Box d) (A B : List (Box k)) (g : Point k → Point d) : Prop where
  pa : Elm.Pure A
  pb : Elm.Pure B
  total_length : A.length+B.length=(graft b L).length
  count : B.length=drops L b
  low : ∀ p, tally A p≤tally L (g p)
  joint : ∀ p, tally A p+tally B p=tally (graft b L) (g p)

theorem adjoining {a : Box k} {G : List (Box k)} (u : Wall.AllPair a) (v : Elm.Pure G) :
    Elm.Pure (a::G) := by
  intro x w
  rcases List.mem_cons.mp w with rfl|t
  · exact u
  exact v _ t

theorem build (L : List (Box d)) (b : Box d) {f : Box d → Box k} {g : Point k → Point d}
    (s : ∀ a, key a=key b → Wall.AllPair (f a) ∧ ∀ p, hit (f a) p=hit a (g p)) :
    ∃ A B, Trace L b A B g := by
  induction L with
  | nil => exact ⟨[],[],fun _ t => by contradiction,fun _ t => by contradiction,
      rfl,rfl,fun _ => Nat.le_refl _,fun _ => rfl⟩
  | cons c L ih =>
    obtain ⟨A,B,u,v,r,t,w,z⟩ := ih
    have e : drops (c::L) b=lower b c+drops L b := by rw [drops,total_cons];rfl
    by_cases m : live b c
    · obtain ⟨cp,cq⟩ := s _ (shape m).1
      have y : graft b (c::L)=hull b c::graft b L := by rw [graft,ite_eq_left m]
      by_cases a : StepOut b c
      · have x : lower b c=1 := by rw [lower,ite_eq_left ⟨m,a⟩]
        refine ⟨A,f (hull b c)::B,u,adjoining cp v,?_,?_,?_,?_⟩
        · rw [y,List.length_cons,List.length_cons];omega
        · rw [e,x,List.length_cons,t,Nat.add_comm]
        · intro p
          change tally A p≤hit c (g p)+tally L (g p)
          have := w p
          omega
        intro p
        rw [y]
        change tally A p+(hit (f (hull b c)) p+tally B p)=
          hit (hull b c) (g p)+tally (graft b L) (g p)
        rw [cq,←z]
        omega
      have x : lower b c=0 := by simp [lower,a]
      refine ⟨f (hull b c)::A,B,adjoining cp u,v,?_,?_,?_,?_⟩
      · rw [y,List.length_cons,List.length_cons];omega
      · rw [e,x,Nat.zero_add,t]
      · intro p
        change hit (f (hull b c)) p+tally A p≤hit c (g p)+tally L (g p)
        rw [cq]
        have j := Wryneck.one (g p) m
        rw [x] at j
        exact Nat.add_le_add j (w p)
      intro p
      rw [y]
      change hit (f (hull b c)) p+tally A p+tally B p=
        hit (hull b c) (g p)+tally (graft b L) (g p)
      rw [cq,Nat.add_assoc,z]
    have y : graft b (c::L)=graft b L := by rw [graft,ite_eq_right m]
    refine ⟨A,B,u,v,by rwa [y],by simp [e,t,lower,m],?_,fun p => by rw [y,z]⟩
    intro p
    change tally A p≤hit c (g p)+tally L (g p)
    exact Nat.le_trans (w p) (Nat.le_add_left _ _)

end Ternary.Kiwi
