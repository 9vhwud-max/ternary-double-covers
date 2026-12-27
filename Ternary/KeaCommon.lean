import Ternary.KeaSplit

/-! Use the shared occurrence to transfer flat columns. -/
namespace Ternary.Kea
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine Jay
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


variable {B : List (Box d)}

theorem flat_join (r : Team A B) (a : Flat A j) (b : Flat B j) : Flat (A++B) j := by
  obtain ⟨t,ta,tb⟩ := r.shared
  have e (x) (hx : x∈A++B) : axis x j=axis t j := by
    rcases List.mem_append.mp hx with h|h
    · exact a _ h _ ta
    exact b _ h _ tb
  exact fun x hx y hy => (e x hx).trans (e y hy).symm

theorem tri_left (r : Team A B) (b : Flat B j) (g : Tri (A++B) j) : Tri A j := by
  obtain ⟨t,ta,tb⟩ := r.shared
  intro v
  obtain ⟨x,hx,ex⟩ := g v
  rcases List.mem_append.mp hx with m|m
  · exact ⟨x,m,ex⟩
  exact ⟨t,ta,(b _ tb _ m).trans ex⟩

theorem tri_right (r : Team A B) (a : Flat A j) (g : Tri (A++B) j) : Tri B j := by
  obtain ⟨t,ta,tb⟩ := r.shared
  intro v
  obtain ⟨x,hx,ex⟩ := g v
  rcases List.mem_append.mp hx with m|m
  · exact ⟨t,tb,(a _ ta _ m).trans ex⟩
  exact ⟨x,m,ex⟩

theorem paired_left (r : Team A B) (b : Flat B j) (a : Paired A j) : Paired (A++B) j := by
  obtain ⟨t,ta,tb⟩ := r.shared
  intro x hx
  rcases List.mem_append.mp hx with m|m
  · exact a x m
  rw [b _ m _ tb]
  exact a t ta

theorem paired_right (r : Team A B) (a : Flat A j) (b : Paired B j) : Paired (A++B) j := by
  obtain ⟨t,ta,tb⟩ := r.shared
  intro x hx
  rcases List.mem_append.mp hx with m|m
  · rw [a _ m _ ta]
    exact b t tb
  exact b x m

end Ternary.Kea
