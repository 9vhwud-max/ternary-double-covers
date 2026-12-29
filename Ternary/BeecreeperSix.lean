import Ternary.BeecreeperRow

/-! Unique completion contradicts five vertices, without any assumption on the mask list. -/
namespace Ternary.Beecreeper
open Lower Chart
set_option maxHeartbeats 4630000
set_option maxRecDepth 4636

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
theorem impossible (h : DawnMix.Mixed L M) (z : Reduced L M)
    (s : Ploverling.Split L A C) (p : A.length=5) : False := by
  have r := s.left (Pipipi.ordinary h)
  have y := clique_five h z s p
  have t (b) (u : b∈A) (c) (v : c∈A) (e : b≠c) : depth b c=2 := by
    obtain ⟨_,m⟩ := front u v e
    exact uniform h z s p m
  have j : A.Nodup := by
    have w := s.perm.nodup (no_repetitions h z)
    exact w.sublist (List.sublist_append_left _ _)
  match A with
  | b::c::a::v::B =>
    have w : b∈b::c::a::v::B := by simp
    have u : c∈b::c::a::v::B := by simp
    have f : a∈b::c::a::v::B := by simp
    have g : v∈b::c::a::v::B := by simp
    simp only [List.nodup_cons,List.mem_cons,not_or] at j
    have e := pure_clique r y w u
    have m := pure_clique r y w f
    have n := pure_clique r y w g
    have D : b≠c := fun i => j.1.1 i
    have E : b≠a := fun i => j.1.2.1 i
    have F : b≠v := fun i => j.1.2.2.1 i
    have G : c≠a := fun i => j.2.1.1 i
    have H : c≠v := fun i => j.2.1.2.1 i
    have I : a≠v := fun i => j.2.2.1.1 i
    exact I (Weaverbird.unique e m n (apart r w u f D E G) (apart r w u g D F H)
      (by rw [t _ w _ u D,t _ w _ f E,t _ u _ f G])
      (by rw [t _ w _ u D,t _ w _ g F,t _ u _ g H]))
  | [] | [_] | [_,_] | [_,_,_] => simp at p

theorem six (h : DawnMix.Mixed L M) (z : Reduced L M)
    (s : Ploverling.Split L A C) (p : 0<A.length) : 6≤A.length := by
  have := at_least_five h z s p
  have := show A.length≠5 from impossible h z s
  omega

end Ternary.Beecreeper
