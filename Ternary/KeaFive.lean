import Ternary.KeaFour

/-! Three tricoloured axes in a five-list leave all other sides constant. -/
namespace Ternary.Kea
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine Jay
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


theorem union_five {B : List (Box d)} (r : Team A B) (s : A.length+B.length≤6)
    (u : Tri (A++B) j) (v : Tri (A++B) k) (e : j≠k) :
    Paired (A++B) j ∧ ∀ z, z≠j → z≠k → Flat (A++B) z := by
  have := r.order
  have := r.two
  by_cases b : B.length≤3
  · exact split_three r (by omega) b u v e
  have a (l) : Flat A l := short_flat r.left (by omega) l
  obtain ⟨g,h⟩ := rigid_four r.right (by omega) (tri_right r (a _) u) (tri_right r (a _) v) e
  exact ⟨paired_right r (a _) g,fun z x y => flat_join r (a _) (h z x y)⟩

theorem rigid_five {m : Fin d} (p : FlareCut.Balanced A) (s : A.length≤5)
    (u : Tri A j) (v : Tri A k) (w : Tri A m) (e : j≠k) (f : j≠m) (g : k≠m) :
    Paired A j ∧ ∀ z, z≠j → z≠k → z≠m → Flat A z := by
  cases d with
  | zero => exact Fin.elim0 m
  | succ d =>
    obtain ⟨B,C,r,h,t⟩ := cut p s w
    obtain ⟨a,rfl⟩ := old_onto m j f
    obtain ⟨b,rfl⟩ := old_onto m k g
    obtain ⟨x,y⟩ := union_five r (by omega) (span_tri t u) (span_tri t v)
      (fun z => e (by rw [z]))
    refine ⟨span_pair t x,?_⟩
    intro l hj hk hm
    obtain ⟨c,rfl⟩ := old_onto m l hm
    exact span_flat t (y c (fun q => hj (by rw [q])) (fun q => hk (by rw [q])))

theorem no_four {m y : Fin d} (p : FlareCut.Balanced A) (s : A.length≤5)
    (u : Tri A j) (v : Tri A k) (w : Tri A m) (x : Tri A y)
    (e : j≠k) (f : j≠m) (g : k≠m) (a : y≠j) (b : y≠k) (c : y≠m) : False :=
  not_flat x ((rigid_five p s u v w e f g).2 y a b c)

end Ternary.Kea
