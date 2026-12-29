import Ternary.IndigochickExits

/-! Apply half-price competition to thin triangles with two compulsory stars. -/
namespace Ternary.Indigochick
open Lower Chart
set_option maxHeartbeats 4020000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Fruitdove Longbill Fantailshrike Desertlark Gyrfalcon Trumpeter Plumetail Whimbrel Treetop Shortwing Hawkowl Forktail Duskywing Pinkfoot
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p r s t u : Box d} {A : List (Box d)}

variable {z q : Window d} {j k : Fin d}
variable {E B : Window d → Prop} {g : Window d → Box d}
theorem labels (h : CometCore.Twice L) (u : a∈L) (v : b∈L) :
    ∃ g, Labels L a b g := by
  refine Classical.axiomOfChoice (r:=fun y p => Target L a b y → Apex L a b p y) ?_
  intro y
  by_cases m : Target L a b y
  · obtain ⟨p,l⟩ := link h m.2 u v m.1
    exact ⟨p,fun _ => l⟩
  exact ⟨a,fun r => False.elim (m r)⟩

theorem colours (L : List (Box d)) : ∃ P : List (Box d), P.Nodup ∧ ∀ a∈L, a∈P := by
  induction L with
  | nil => exact ⟨[],List.nodup_nil,fun _ i => False.elim (List.not_mem_nil i)⟩
  | cons a L ih =>
    obtain ⟨P,n,v⟩ := ih
    by_cases m : a∈P
    · exact ⟨P,n,fun p i => (List.mem_cons.mp i).elim (fun k => k.symm ▸ m) (v p)⟩
    refine ⟨a::P,List.nodup_cons.mpr ⟨m,n⟩,?_⟩
    intro b i
    exact List.mem_cons.mpr ((List.mem_cons.mp i).imp_right (v b))

theorem price (h : CometCore.Twice L) (u : a∈L) (v : b∈L)
    (f : ∀ z, ¬E z → Safe L a b z) (n : ∀ z, B z → Ready L a b z)
    (w : ∀ z, ¬E z → ¬B z → ¬Clash L z a b) :
    2*census 1 1 (ind (Target L a b)) ≤ 2*census 1 1 (ind E)+census 1 1 (ind B) := by
  obtain ⟨g,r⟩ := labels h u v
  obtain ⟨P,p,c⟩ := colours L
  refine Citrine.discount (t:=g) (P:=P) (q:=plan a b) ?_ p
    (fun z k => (n z k).1) ?_ (funded_exits h r f n)
  · intro y t
    exact c _ (r y t).2.2.1
  intro z e b y x i j
  apply Classical.byContradiction
  intro a
  exact w z e b ⟨_,_,⟨y,.inr i.1,i.2.2,r y i.2⟩,⟨x,.inr j.1,j.2.2,r x j.2⟩,a⟩

end Ternary.Indigochick
