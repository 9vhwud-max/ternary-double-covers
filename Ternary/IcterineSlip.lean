import Ternary.IcterineRow

/-! Buy only the occurrences which can pay at the other star. -/
namespace Ternary.Icterine
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


def slip (L : List (Box (d+1))) (i y : Fin (d+1)) (v : Fin 3) :=
  (L.filter (fun b => decide (axis b i=.omitOne v ∧ Hawfinch.unit (axis b y)=1))).map
    (fun b => shrink b i)

theorem slip_cost (L : List (Box (d+1))) (i y : Fin (d+1)) (v : Fin 3) :
    (slip L i y v).length=tickets L y i v := by
  unfold slip tickets
  rw [List.length_map,←count_filter]
  apply congrArg (total L)
  funext b
  have z := Flare.sizes (axis b y)
  have ht : Hawfinch.unit (axis b y)=0 ∨ Hawfinch.unit (axis b y)=1 := by
    unfold Hawfinch.unit;omega
  rcases ht with e|e <;> simp [e]

theorem one_ticket {y : Fin d} (s : singlesAt A j≤5) :
    ∃ v, tickets A j y v≤1 := by
  have := tally_tickets A j y
  by_cases a : tickets A j y 0≤1
  · exact ⟨0,a⟩
  by_cases b : tickets A j y 1≤1
  · exact ⟨1,b⟩
  exact ⟨2,by omega⟩

theorem slip_witness (p : FlareCut.Balanced L) (i : Fin (d+1)) (x : Window d)
    (h : Paid L U (KiteFace.star i x)) (b : ¬Paid (singles L i) (singles U i) x)
    (j : Fin d) (e : axis x j=none) (v : Fin 3) :
    ∃ a∈slip L i (old i j) v, 0<oddHit x a := by
  have q := NovaCover.point p i v x
  unfold Paid at h b
  rw [NovaCover.freeCount] at h
  obtain ⟨c,hc,f⟩ := witness (A:=bucket L i (.omitOne v)) (x:=x) (by omega)
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
  obtain ⟨u,g⟩ := mark_one f e
  have hf : Hawfinch.unit (axis a (old i j))=1 := by
    unfold Hawfinch.unit
    rw [←old_box,g,show DawnMix.size (.one u)=1 from side_mass _]
  refine ⟨shrink a i,List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨(List.mem_filter.mp ha).1,
    decide_eq_true ⟨of_decide_eq_true (List.mem_filter.mp ha).2,hf⟩⟩,rfl⟩,f⟩

end Ternary.Icterine
