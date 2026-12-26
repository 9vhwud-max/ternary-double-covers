import Ternary.AukRigid

/-! Every one of four live directions must open some line in the panel. -/
namespace Ternary.Auk
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover
open Heron Pine


variable {i j k l : Fin d} {v : Window d}

theorem Firm.sub (h : Firm L I c) (hv : shares I c v) (hj : J ⊆ I) : Firm L J v :=
  ⟨fun i hi u hu => h.1 i (hj hi) u (hv.trans (hu.restrict hj)),
   fun u hu => h.2 u (hv.trans (hu.restrict hj))⟩

theorem unique (h : Double L) (hc : Firm L I c) (hv : shares I c v)
    (mj : j∈I) (mk : k∈I) (ml : l∈I) (jk : j≠k) (jl : j≠l)
    (u : Door L v j k) (r : Door L v j l) : k=l := by
  apply Classical.byContradiction
  intro e
  apply obstruct h jk jl e u r
  apply hc.sub hv
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl <;> assumption

def Found (L : List (Box d)) (I : List (Fin d)) (v : Window d) (k : Fin d) :=
  ∃ w i j, shares I v w ∧ i∈I ∧ j∈I ∧ i≠j ∧ i≠k ∧ j≠k ∧ Spoke L w i j k

theorem found_of_equal (h : Double L) (hc : Firm L I c)
    (mi : i∈I) (mj : j∈I) (mk : k∈I) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (li : live L c i=1) (lj : live L c j=1) (lk : live L c k=1)
    (e : colour L c i k=colour L c j k) : Found L I c k := by
  have sub : [i,j,k] ⊆ I := by
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl <;> assumption
  obtain ⟨w,hw,p|q⟩ := force h ij ik jk (hc.sub (same I c) sub) li lj lk e
  · exact ⟨w,i,j,hw.restrict sub,mi,mj,ij,ik,jk,p⟩
  exact ⟨w,j,i,hw.restrict sub,mj,mi,Ne.symm ij,jk,ik,q⟩

/-- In a clean light panel, each of four live axes opens a line. -/
theorem quartet (h : Double L) (hc : Firm L I c)
    (mi : i∈I) (mj : j∈I) (ml : l∈I) (mk : k∈I)
    (ij : i≠j) (il : i≠l) (jl : j≠l) (ik : i≠k) (jk : j≠k) (lk : l≠k)
    (hi : live L c i=1) (hj : live L c j=1) (hl : live L c l=1)
    (hk : live L c k=1) : Found L I c k := by
  have pigeon : ∀ a b c : Bool, a=b ∨ a=c ∨ b=c := by decide
  rcases pigeon (colour L c i k) (colour L c j k) (colour L c l k) with e|e|e
  · exact found_of_equal h hc mi mj mk ij ik jk hi hj hk e
  · exact found_of_equal h hc mi ml mk il ik lk hi hl hk e
  exact found_of_equal h hc mj ml mk jl jk lk hj hl hk e

end Ternary.Auk
