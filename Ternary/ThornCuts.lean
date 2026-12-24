import Ternary.ThornCross

/-! Projection identities for the marked table and all five cuts. -/
namespace Ternary.Thorn
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar Quill
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096


abbrev S (L : List (Box 5)) (i : Fin 5) (v : Fin 3) := table (restrictList L i v)
abbrev Bcut (L : List (Box 5)) (i : Fin 5) (v : Fin 3) := band (S L i v)
abbrev Rcut (L : List (Box 5)) (i : Fin 5) (v : Fin 3) := tri (S L i v)
abbrev matrix (L : List (Box 5)) := gather (grid L)

theorem cut_eq (L : List (Box 5)) (i : Fin 5) :
    massRow (Cedar.project (grid L) i).1 (Cedar.project (grid L) i).2 =
      add4 (add4 (S L i 0) (S L i 1)) (S L i 2) := by
  have u (m : Word Bool 4) := Joint.together L i m
  simp only [sum3,Nat.two_mul] at u
  rw [project_grid]
  simp only [S,massRow,part5,add4,add,shape,table,Prod.mk.injEq]
  exact ⟨⟨⟨⟨u _,u _⟩,⟨u _,u _⟩⟩,⟨⟨u _,u _⟩,⟨u _,u _⟩⟩⟩,⟨⟨⟨u _,u _⟩,⟨u _,u _⟩⟩,⟨⟨u _,u _⟩,⟨u _,u _⟩⟩⟩⟩

theorem cut_cap (L : List (Box 5)) (i : Fin 5) (v : Fin 3) :
    fits4 (S L i v) (add4 (Cedar.project (grid L) i).1 (Cedar.project (grid L) i).2)=true := by
  rw [project_grid]
  simp only [S,fits4,Xylem.fits,part5,add4,add,shape,table,Bool.and_eq_true]
  repeat' first | exact decide_eq_true (Joint.cap L i _ v) | constructor

theorem cut_band (L : List (Box 5)) (i : Fin 5) :
    ((band (Cedar.project (grid L) i).1).plus (band (Cedar.project (grid L) i).2)).plus
      (band (Cedar.project (grid L) i).2) =
        ((Bcut L i 0).plus (Bcut L i 1)).plus (Bcut L i 2) := by
  have e := congrArg band (cut_eq L i)
  rw [massRow,← Cedar.plus_assoc,band_sum,band_sum,band_sum,band_sum] at e
  exact e

theorem cut_tri (L : List (Box 5)) (i : Fin 5) :
    ((tri (Cedar.project (grid L) i).1).plus (tri (Cedar.project (grid L) i).2)).plus
      (tri (Cedar.project (grid L) i).2) =
        ((Rcut L i 0).plus (Rcut L i 1)).plus (Rcut L i 2) := by
  have e := congrArg tri (cut_eq L i)
  rw [massRow,← Cedar.plus_assoc,tri_sum,tri_sum,tri_sum,tri_sum] at e
  exact e

theorem cut_band_le (L : List (Box 5)) (i : Fin 5) (v : Fin 3) :
    (Bcut L i v).ltEq ((band (Cedar.project (grid L) i).1).plus
      (band (Cedar.project (grid L) i).2))=true := by
  rw [← band_sum]
  exact band_fit (cut_cap L i v)

theorem cut_tri_le (L : List (Box 5)) (i : Fin 5) (v : Fin 3) :
    (Rcut L i v).ltEq ((tri (Cedar.project (grid L) i).1).plus
      (tri (Cedar.project (grid L) i).2))=true := by
  rw [← tri_sum]
  exact tri_fit (cut_cap L i v)

theorem cut_size (L : List (Box 5)) (i : Fin 5) :
    (Bcut L i 0).tot + (Bcut L i 1).tot + (Bcut L i 2).tot = Birch.size L i := by
  simp only [Bcut,S,band_size]
  rfl

theorem cut_volume (L : List (Box 5)) (i : Fin 5) :
    (Rcut L i 0).tot + (Rcut L i 1).tot + (Rcut L i 2).tot = Birch.size L i := by
  simp only [Rcut,S,tri_size]
  rfl

theorem iu_sum (L : List (Box 5)) :
    (matrix L).iu = ((Bcut L 4 0).plus (Bcut L 4 1)).plus (Bcut L 4 2) :=
  cut_band L 4

theorem ju_sum (L : List (Box 5)) :
    (matrix L).ju = ((Bcut L 3 0).plus (Bcut L 3 1)).plus (Bcut L 3 2) :=
  cut_band L 3

theorem iu_width (L : List (Box 5)) : (matrix L).iu.tot = Birch.size L 4 := by
  rw [iu_sum,band_plus,band_plus,cut_size]

theorem ju_width (L : List (Box 5)) : (matrix L).ju.tot = Birch.size L 3 := by
  rw [ju_sum,band_plus,band_plus,cut_size]

theorem band_rent {L : List (Box 5)} (h : Double L) {i : Fin 5} {x : Band}
    (e : x = ((Bcut L i 0).plus (Bcut L i 1)).plus (Bcut L i 2)) :
    144 ≤ 2*x.tot + x.r.h := by
  have d (v) : 48 ≤ 2*(Bcut L i v).tot+(Bcut L i v).r.h := band_pay (restrict_double h i v)
  have := d 0; have := d 1; have := d 2
  rw [e,band_plus,band_plus]
  change 144 ≤ 2*_ + ((Bcut L i 0).r.h+(Bcut L i 1).r.h+(Bcut L i 2).r.h)
  omega

variable {L : List (Box 5)} {v : Fin 3}

theorem Marked.total (h : Marked L v) : (matrix L).ranks.sum = 41 := by
  rw [matrix,gather_hist]; exact (size5 L).trans h.count

theorem Marked.mass (h : Marked L v) : (matrix L).tot = 41 :=
  (Mat.tot_eq _).trans h.total

theorem Marked.bound (h : Marked L v) (i : Fin 5) : (matrix L).slot.base ≤ Birch.size L i := by
  rw [Slot.base,Mat.n_eq h.total,iu_width]; exact h.first i

end Ternary.Thorn
