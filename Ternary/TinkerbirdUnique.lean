import Ternary.TinkerbirdJoint

/-! A short mask list determines a mark signal by values on exterior stars and holes. -/
namespace Ternary.Tinkerbird
open Lower Chart
set_option maxHeartbeats 3240000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {B : List (Box d)} {V : List (Box (d+1))}
open Treecreeper
variable {X : Path (Fin d)} {j : Fin (d+1)} {u : Cut}
open Broadbill Fernbird
variable {i : Fin d} {N : List (Box d)} {Y : Path (Fin d)}
open Songlark Treepie
theorem along_eq {x y : Window d} (t : Along X x) (z : Along X y)
    (e : Coincide X x y) : x=y := by
  apply Weka.equality
  intro i
  by_cases a : Free X i
  · exact e _ a
  obtain ⟨⟨k,u⟩,m,g⟩ := List.mem_map.mp
    (Classical.byContradiction a : i∈X.map Prod.fst)
  change k=i at g
  subst i
  exact (t _ m).trans (z _ m).symm

theorem detect (h : Short M X) (c : Contrast A B X) :
    ∃ w, Along X w ∧ Active.count M w=0 ∧ bit A w≠bit B w := by
  obtain ⟨x,y,t,z,e,g,v⟩ := joint (fun _ => Iff.rfl) h c
  rw [←along_eq t z e] at v
  exact ⟨x,t,g,v⟩

theorem unique (h : Short M X)
    (p : ∀ w, Along X w → External X w → bit A w=bit B w)
    (e : ∀ w, Along X w → Active.count M w=0 → bit A w=bit B w) :
    ∀ w, Along X w → bit A w=bit B w := by
  intro w t
  apply Classical.byContradiction
  intro a
  obtain ⟨x,m,l,u⟩ := detect (A:=A) (B:=B) h ⟨p,w,t,a⟩
  exact u (e x m l)

theorem charge (s : Valid X) (h : Net M X 1) (c : Contrast A B X)
    (e : ∀ w, Along X w → bit A w≠bit B w → 0<Active.count M w) :
    2^(d-X.length)≤mass id M X := by
  apply Nat.le_of_not_lt
  intro b
  obtain ⟨x,m,l,u⟩ := detect (M:=M) ⟨s,h,b⟩ c
  have := e x m u
  omega

end Ternary.Tinkerbird
