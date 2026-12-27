import Ternary.MynahFan

/-! A remaining pair column can be constant on at most one section. -/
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


variable {m l : Fin d} {u v w : Fin 3}

def Still (L : List (Box (d+1))) (i : Fin (d+1)) (j : Fin d) (u v : Fin 3) :=
  Flat (block L i u++block L i v) j

theorem Fan.either_col (f : Fan L i j k m) (e : u≠v)
    (a : Paired L (old i l)) :
    Tri (block L i u++block L i v) l ∨ Still L i l u v := by
  by_cases h : Tri (block L i u++block L i v) l
  · exact .inl h
  right
  refine four_flat (two_blocks f.even (pairs f.six f.big) e)
    (by rw [List.length_append,block_two f.six f.big,block_two f.six f.big];decide)
    (f.nodup e) ?_ h
  intro b hb
  rcases List.mem_append.mp hb with r|r <;>
    obtain ⟨c,hc,_,rfl⟩ := block_side r <;> rw [old_box] <;> exact a _ hc

theorem Fan.two (f : Fan L i j k m) (t : Tri L (old i l))
    (e : u≠v) (g : u≠w) (h : v≠w)
    (x : Still L i l u v) (y : Still L i l v w) : False := by
  obtain ⟨a,ha⟩ := List.exists_mem_of_length_pos (show 0<(block L i v).length from
    by rw [block_two f.six f.big];decide)
  have z : ∀ u v w r : Fin 3, u≠v → u≠w → v≠w → r=u ∨ r=v ∨ r=w := by
    decide +kernel
  have r (b) (hb : b∈L) : axis b (old i l)=axis a l := by
    obtain ⟨c,kc⟩ := pairs f.six f.big _ hb
    have s := block_mem hb kc
    rw [←old_box]
    rcases z u v w c e g h with rfl|rfl|rfl
    · exact x _ (List.mem_append.mpr (.inl s)) _ (List.mem_append.mpr (.inr ha))
    · exact x _ (List.mem_append.mpr (.inr s)) _ (List.mem_append.mpr (.inr ha))
    exact y _ (List.mem_append.mpr (.inr s)) _ (List.mem_append.mpr (.inl ha))
  exact not_flat t (fun b hb c hc => (r b hb).trans (r c hc).symm)

end Ternary.Mynah
