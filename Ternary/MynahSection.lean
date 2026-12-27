import Ternary.MynahStill

/-! Constant sections cost four occurrences of the same colour. -/
namespace Ternary.Mynah
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine Jay Kea Lyrebird Motmot
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


variable {m l : Fin d} {u v : Fin 3}

theorem section_pop (L : List (Box (d+1))) (i : Fin (d+1)) (l : Fin d) (s : Fin 3)
    (e : u≠v) :
    pop (block L i u++block L i v) l s ≤ pop L (old i l) s := by
  have r {α : Type} (B C : List α) (h : α → Nat) :
      total (B++C) h=total B h+total C h := by simp [total]
  rw [pop,r,block,block,bucketSum,bucketSum,←total_plus,pop]
  apply total_le
  intro b _
  rw [old_box]
  by_cases a : axis b i=.omitOne u
  · simp [a,e]
  rw [ite_eq_right a];simp only [Nat.zero_add]
  split <;> omega

theorem Fan.pop_four (f : Fan L i j k m)
    (r : Paired L (old i l)) (e : u≠v) (x : Still L i l u v) :
    ∃ s, 4≤pop L (old i l) s := by
  obtain ⟨a,ha⟩ := List.exists_mem_of_length_pos (show 0<(block L i u).length from
    by rw [block_two f.six f.big];decide)
  obtain ⟨b,hb,_,rfl⟩ := block_side ha
  obtain ⟨s,hs⟩ := r _ hb
  refine ⟨s,Nat.le_trans ?_ (section_pop L i l s e)⟩
  have q : total (block L i u++block L i v) (fun _ => 1)=4 := by
    rw [total_const,List.length_append,block_two f.six f.big,block_two f.six f.big]
  rw [←q,pop]
  apply total_le
  intro y hy
  rw [x _ hy _ (List.mem_append.mpr (.inl ha)),old_box,hs,ite_eq_left rfl]
  exact Nat.le_refl 1

theorem Fan.vertical (f : Fan L i j k m) (g : Paired L (old i k))
    (h : Paired L (old i m)) (e : u≠v)
    (r : Tri (block L i u++block L i v) j) :
    Still L i k u v ∨ Still L i m u v := by
  rcases f.either_col e g with a|a
  · rcases f.either_col e h with b|b
    · exact (f.limit e ⟨r,a,b⟩).elim
    exact .inr b
  exact .inl a

end Ternary.Mynah
