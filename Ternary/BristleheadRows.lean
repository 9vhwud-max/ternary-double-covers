import Ternary.TapaculoMinimum

/-! The cyclic packet and its products have an omitted position and a mobile position in each row. -/
namespace Ternary.Bristlehead
open Lower Chart
set_option maxHeartbeats 3220000
set_option maxRecDepth 4096

open Greylag Rosella Piculet Yellowhammer Seedeater Tapaculo Guira
variable {n k : Nat} {R : List (Row (Fin n))}
theorem cyclic (r : Row (Fin 7)) (h : r∈base) : Mobile r ∧ Tapaculo.Mark r := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  unfold Mobile Tapaculo.Mark
  exact (show ∀ a : Fin 7, (∃ i, cycle a i=2) ∧ (∃ i, cycle a i=0) by decide) j

theorem seven : Minimum model 134 := by
  have y := clean_min Yellowhammer.clear (fun _ h => (cyclic _ h).1)
    (fun _ h => (cyclic _ h).2)
  rw [Yellowhammer.length] at y
  exact y

theorem persists {S : List (Row (Fin n))} (r : Row (Fin (7+n)))
    (h : r∈product base S) : Mobile r ∧ Tapaculo.Mark r := by
  obtain ⟨x,t,b⟩ := List.mem_flatMap.mp h
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp b
  obtain ⟨⟨i,e⟩,⟨j,w⟩⟩ := cyclic _ t
  exact ⟨⟨Fin.castAdd n i,by rw [Seedeater.left,e]⟩,
    ⟨Fin.castAdd n j,by rw [Seedeater.left,w]⟩⟩

structure Packet (R : List (Row (Fin n))) (k : Nat) : Prop where
  clash : R.Pairwise Clash
  count : R.length=7^(k+1)
  cheap : Twite.Discount 2 7 R
  rows : ∀ r∈R, Mobile r ∧ Tapaculo.Mark r

theorem system (h : 7*(k+1)≤n) : ∃ R : List (Row (Fin n)), Packet R k := by
  obtain ⟨S,c,w,z⟩ := Twite.pack (by decide : 2≤7) Yellowhammer.clear Twite.cyclic
    (n:=n-7) (k:=k) (by omega)
  have v : ∃ R : List (Row (Fin (7+(n-7)))), Packet R k := by
    refine ⟨product base S,Seedeater.clear Yellowhammer.clear c,?_,
      Twite.combine Twite.cyclic z,fun _ b => persists _ b⟩
    rw [Seedeater.size,w,Yellowhammer.length,Nat.pow_succ,Nat.mul_comm]
  rw [Nat.add_sub_of_le (by omega : 7≤n)] at v
  exact v

end Ternary.Bristlehead
