import Ternary.BowerbirdTable

/-! Read the actual one-star price in any order. -/
namespace Ternary.Bowerbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow Nunbird
open Nighthawk
variable {V : List (List (Box d))} {B : List (Box d)} {a b : Box d}
  {x y : Fin d}
open Bustard
variable {G : List (List (Box (d+1)))} {u v : Fin d}

theorem star_fee (p : Panel L) (t : Twice L) :
    save (cut (bit L) none)=oneStar L 0 := by
  rcases fork p with q|⟨v,k⟩
  · exact pair_bill p t q
  have a := exact_save (panel_sub p (crop_row _ (some v))) (project_twice t v)
  rw [star_single k,singleton_row k,oneStar,variesAt,ite_eq_right (single_fixed k),Nat.add_zero]
  rw [singleton_row k] at a
  simp only [Greylag.live,Row,List.length_map] at a
  by_cases e : L=[]
  · subst L
    rw [show fee ([] : List (Box (d+1)))=0 from rfl,Nat.mul_zero]
    simpa [Row] using a
  obtain ⟨b,m⟩ := List.exists_mem_of_ne_nil L e
  have u : pin L 0=1 := (pin_value p m 0).trans (by change zed b.1=1;rw [k b m];rfl)
  rw [u,Nat.one_mul,fee,Greylag.live]
  unfold Row;omega

theorem star_total (h : Regular G) :
    Railbird.base G (lower bit none)=sidePrice G 0 := by
  unfold Railbird.base sidePrice
  apply congrArg List.sum
  apply List.map_congr_left
  exact fun C m => star_fee (h.panel C m) (twice h m)

theorem shift_changes (R : Order d) (C : List (Box d)) (i : Fin d) :
    Changes (C.map (reorder R.read)) i ↔ Changes C (R.read i) := by
  constructor
  · rintro ⟨b,m,c,n,t⟩
    obtain ⟨u,p,rfl⟩ := List.mem_map.mp m
    obtain ⟨v,q,rfl⟩ := List.mem_map.mp n
    rw [read_at,read_at] at t
    exact ⟨u,p,v,q,t⟩
  rintro ⟨u,p,v,q,t⟩
  exact ⟨_,List.mem_map_of_mem p,_,List.mem_map_of_mem q,by rw [read_at,read_at];exact t⟩

theorem shift_pin (R : Order d) (C : List (Box d)) (i : Fin d) :
    PairsAt (C.map (reorder R.read)) i ↔ PairsAt C (R.read i) := by
  simp [PairsAt,read_at]

theorem shift_star (R : Order d) (C : List (Box d)) (i : Fin d) :
    oneStar (C.map (reorder R.read)) i=oneStar C (R.read i) := by
  simp only [oneStar,pin,variesAt,shift_changes,shift_pin,fee,Greylag.live,List.length_map]

theorem shift_total (R : Order d) (V : List (List (Box d))) (i : Fin d) :
    sidePrice (orderGroups R V) i=sidePrice V (R.read i) := by
  simp [sidePrice,orderGroups,total,Function.comp_def,shift_star]

end Ternary.Bowerbird
