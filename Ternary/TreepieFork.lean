import Ternary.TreepieNet

/-! At least two letter continuations remain short in every free direction. -/
namespace Ternary.Treepie
open Lower Chart
set_option maxHeartbeats 3230000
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
open Songlark
theorem tail (h : Net M X 1) (u : Cut) :
    Net M ((i,u)::X) 1 := by
  rintro w t y
  obtain ⟨k,f,g⟩ := y.resolve_left (by decide)
  have z : k≠i ∧ Free X k := by simpa [Free] using f
  exact h _ (fun e m => t e (List.mem_cons_of_mem _ m)) (.inr ⟨k,z.2,g⟩)

theorem star (h : Net M X 1) (e : Free X i) :
    Net M ((i,none)::X) 0 := by
  intro w t _
  exact h _ (fun b m => t b (List.mem_cons_of_mem _ m))
    (.inr ⟨i,e,t _ List.mem_cons_self⟩)

theorem select (g : Fin 3 → Nat) (b : Nat) (a : ∀ v, b≤g v+1)
    (t : g 0+g 1+g 2+2≤3*b) :
    ∃ u v, u≠v ∧ g u<b ∧ g v<b := by
  have := a 0;have := a 1;have := a 2
  by_cases l : g 0<b
  · by_cases m : g 1<b
    · exact ⟨0,1,by decide,l,m⟩
    exact ⟨0,2,by decide,l,by omega⟩
  exact ⟨1,2,by decide,by omega,by omega⟩

theorem fork (h : Short M X) (e : Free X i) :
    ∃ u v : Fin 3, u≠v ∧ Short M ((i,some u)::X) ∧ Short M ((i,some v)::X) := by
  have z := tight h
  have w := length_le (valid_more h.1 e none)
  rw [List.length_cons] at w
  rw [binary (by omega : X.length<d)] at z
  have m (v : Fin 3) :=
    price (valid_more h.1 e (some v)) (tail h.2.1 _) (by decide)
  have := price (valid_more h.1 e none) (star h.2.1 e) (by decide)
  have := mass_sum id M X i
  simp only [Greylag.four,List.length_cons] at *
  obtain ⟨a,b,t,u,v⟩ := select (fun v => mass id M ((i,some v)::X))
    (2^(d-(X.length+1))) m (by omega)
  exact ⟨a,b,t,⟨valid_more h.1 e _,tail h.2.1 _,u⟩,valid_more h.1 e _,tail h.2.1 _,v⟩

end Ternary.Treepie
