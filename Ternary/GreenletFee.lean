import Ternary.IndigochickPrice

/-! Symmetric prices for all rows, in half units. -/
namespace Ternary.Greenlet
open Lower Chart
set_option maxHeartbeats 4030000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Indigochick Fruitdove Longbill Fantailshrike Desertlark Gyrfalcon Trumpeter Plumetail Whimbrel Treetop Shortwing Hawkowl Forktail Duskywing Pinkfoot
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p r s t u : Box d} {A : List (Box d)}

variable {z q : Window d} {j k : Fin d}
variable {E B : Window d → Prop} {g : Window d → Box d}
noncomputable def fee (L : List (Box d)) (x : Window d) (a b : Box d) : Nat :=
  if Safe L a b x then
    if Clash L x a b then if Ready L a b x then 1 else 2 else 0
  else 2

noncomputable def due (L : List (Box d)) (x : Window d) := duos L (fee L x)

theorem safe_flip (v : Safe L a b x) : Safe L b a x := by
  intro p h
  have i := v _ h.rev
  exact ⟨mark_rev i.1,i.2.symm⟩

theorem stop_flip (s : Stop a b p k) : Stop b a p k := by
  rintro ⟨i,u,v,w⟩
  exact s ⟨i,v,u,w⟩

theorem ready_flip (r : Ready L a b x) : Ready L b a x := by
  have e : Target L b a=Target L a b := by
    funext y
    exact propext ⟨fun h => ⟨mark_rev h.1,h.2⟩,fun h => ⟨mark_rev h.1,h.2⟩⟩
  constructor
  · rw [e,plan_rev b a]
    exact r.1
  intro p h
  obtain ⟨j,k,n,u,v⟩ := r.2 _ h.rev
  exact ⟨j,k,n,stop_flip u,stop_flip v⟩

theorem symmetric (L : List (Box d)) (x : Window d) (a b : Box d) :
    fee L x a b=fee L x b a := by
  have f : Safe L a b x ↔ Safe L b a x := ⟨safe_flip,safe_flip⟩
  have k : Ready L a b x ↔ Ready L b a x := ⟨ready_flip,ready_flip⟩
  have u : Clash L x a b ↔ Clash L x b a := ⟨Clash.rev,Clash.rev⟩
  simp [fee,f,k,u]

end Ternary.Greenlet
