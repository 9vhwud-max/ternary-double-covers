import Ternary.OrioleUnique

/-! Every pair of columns of the nine-word example is a grid. -/
namespace Ternary.Oriole
open Lower Chart FiberPair Junco Tilia
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {I J K : Ax} {L M : Fam} {i j k a : Nat} {x y z : W}

def Orthogonal (I : Ax) (L : Fam) :=
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ r q : Z, size (part L i r) j q = 1

theorem nine_grid (h : Valid I L) (d : I.Nodup) (n : Nine I L) : Orthogonal I L := by
  intro i hi j hj ij r q
  have m : (cut L i r).length = 6 := by
    have := len_cut L i r;have := n.2.1;have := n.2.2 i hi r;omega
  have w : (I.erase i).length = 3 := by rw [List.length_erase_of_mem hi,n.1]
  have p := shape_three (h.slice d hi r) (d.erase _) w m
  obtain ⟨u,b,g⟩ := p.2.2 j (erase_in ij.symm hj)
  have y : size (cut L i r) j q = 2 := by
    by_cases z : q = u
    · rw [z];exact b
    have := g q z;omega
  have a := n.2.2 j hj q
  have f := len_cut (part L j q) i r
  unfold size at *
  rw [part_cut] at y
  have e : part (part L i r) j q = part (part L j q) i r := by
    simp only [part,List.filter_filter,Bool.and_comm]
  rw [e];omega

theorem Orthogonal.present (o : Orthogonal I L) (hi : i ∈ I) (hj : j ∈ I)
    (ij : i ≠ j) (r q : Z) : ∃ w ∈ L, w i = r ∧ w j = q := by
  have l : (part (part L i r) j q).length = 1 := o i hi j hj ij r q
  obtain ⟨w,hw⟩ := List.exists_mem_of_length_pos (show 0 < (part (part L i r) j q).length by omega)
  simp only [mem_part] at hw
  exact ⟨w,hw.1.1,hw.1.2,hw.2⟩

theorem Orthogonal.separate (o : Orthogonal I L) (hi : i ∈ I) (hj : j ∈ I) (ij : i ≠ j)
    (hx : x ∈ L) (hy : y ∈ L) (p : x i = y i) (q : x j = y j) : x = y := by
  have l : (part (part L i (y i)) j (y j)).length = 1 := o _ hi _ hj ij _ _
  obtain ⟨w,e⟩ := List.length_eq_one_iff.mp l
  have a : x ∈ part (part L i (y i)) j (y j) := by simp [hx,p,q]
  have b : y ∈ part (part L i (y i)) j (y j) := by simp [hy]
  rw [e,List.mem_singleton] at a b
  exact a.trans b.symm

end Ternary.Oriole
