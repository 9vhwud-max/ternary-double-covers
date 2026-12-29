import Ternary.RosyfinchNonpoints

/-! Transport this smaller exception set through arbitrary outside cuts. -/
namespace Ternary.Rosyfinch
open Lower Chart
set_option maxHeartbeats 3620000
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
open Weka
variable {i : Fin d} {x : Window d}
open Browncreeper
variable {D Q : List (Box d)} {J K : List (Fin d)} {q r : Nat}
variable {W : List (Window d)} {Y : List (Window (d+1))}
open Hornedowl
variable {b c e k : Nat}
open Mistletoebird Meadowlark
theorem branch (h : Leaks L V (J.map (old j)) Y) (u : Cut) :
    Leaks (takeCut L j u) (takeCut V j u) J (rows Y j u) := by
  rintro x z y ⟨l,m,s⟩ b
  have a := h (extendAt x j u) (by rw [count_cut];exact z) (by rw [count_cut];exact y)
    ⟨old j l,List.mem_map.mpr ⟨l,m,rfl⟩,(old_window _ _ _ _).trans s⟩
  refine List.mem_map.mpr ⟨extendAt x j u,List.mem_filter.mpr ⟨a ?_,by simp [at_new]⟩,cancel x⟩
  intro k m p
  obtain ⟨i,c,rfl⟩ := List.mem_map.mp m
  exact b i c (Wheatears.restrict_pressure p)

def LowStar (r b c : Nat) :=
  ∀ (A D : List (Box r)) (J : List (Fin r)) (W : List (Window r)),
    FlareCut.Balanced A → J.length=r → J.Nodup → Leaks A D J W →
      b≤A.length+2*D.length+c*W.length

theorem direct (f : StarFloor r b) : LowStar r b 2 :=
  fun _ _ _ _ p m n t => (base_prices f p m n t).1

theorem coupled (f : StarFloor r b) : LowStar r (b-1) 1 := by
  intro A D J W p m n t
  have := (base_prices f p m n t).2
  omega

end Ternary.Rosyfinch
