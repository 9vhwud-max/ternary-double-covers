import Ternary.PipitTransport

/-! Explicit completions of the three remaining leaves. -/
namespace Ternary.Pipit
open Lower Chart FiberPair Junco Tilia Oriole
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {I J K E H : Ax} {L A B : Fam} {M N : Cargo} {i : Nat} {x y t : W} {b : Crate}

def cell (r s : Z) : Box 4 := (.one r,.one s,.one (s+r),.one (s + -r),())

def cells : List (Box 4) :=
  [cell 0 0,cell 0 1,cell 0 2,cell 1 0,cell 1 1,cell 1 2,cell 2 0,cell 2 1,cell 2 2]

theorem fill_model (x : Point 4) : tally model x + 2*tally cells x = 2 := by
  obtain ⟨a,b,c,d,⟨⟩⟩ := x
  revert a b c d;decide +kernel

theorem affine_bound (q : IsAffine I L) (d : I.Nodup) : Realized I L 1 := by
  have m := q.size.2
  obtain ⟨i,j,k,l,rfl,c,g,p⟩ := q
  obtain ⟨M,r,v⟩ := pull_list d g cells
  refine ⟨M,?_,by rw [m,r];rfl⟩
  intro t
  let u := Oriole.read c [i,j,k,l] t
  have w : tally (L.map (Oriole.write c [i,j,k,l])) u = tally model u :=
    total_perm p (fun b => hit b u)
  rw [←write_freq g,v]
  change tally _ u + 2*tally cells u = 2
  rw [w];exact fill_model _

theorem empty_bound (m : L.length = 2) : Realized [] L 0 := by
  refine ⟨[],?_,by rw [m];rfl⟩
  intro x;rw [empty_count,m];rfl

theorem triangle_bound (m : L.length = 3) (g : ∀ x, freq [i] L x = 2) :
    Realized [i] L 0 := by
  refine ⟨[],?_,by rw [m];rfl⟩
  intro x;rw [g];rfl

end Ternary.Pipit
