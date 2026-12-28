import Ternary.GrouseSkip

/-! A weak second rank excludes the J rate. -/
namespace Ternary.Grouse
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee
variable {L : List (Box 6)} {s t j a b c i : I} {u v w : Letter}


theorem J_need (f : Frame L s u a b c t j) :
    cutFee L s u (shown s t 2)=12 := by
  simp only [cutFee,shown,surface f.sep]
  exact f.cost (fun a b c t j => if t=1 ∧ a+b+c+t+j=2 then 1 else 0)

def loadAt (L : List (Box 6)) (s : I) (u : Letter) (i : I) :=
  cutFee L s u (fun x => bit x i)

theorem rates (f : Frame L s u a b c t j) :
    loadAt L s u a=26 ∧ loadAt L s u b=26 ∧ loadAt L s u c=25 :=
  ⟨f.cost (fun a _ _ _ _ => a),f.cost (fun _ b _ _ _ => b),
    f.cost (fun _ _ c _ _ => c)⟩

theorem nonmain (h : Double L) (n : Violet.Minimum L s u) (d : s≠i)
    (v : Skips L s i) (l : nGap L s 2≤8) : 25≤loadAt L s u i := by
  obtain ⟨a,b,c,t,j,f⟩ := frame_of_minimum h n
  have y := weak_column v u
  obtain ⟨r,k,e⟩ := rates f
  have x := J_need f; have w := J_need f.ij
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,q⟩ := f.sep
  rcases q i with p|p|p|p|p|p
  · exact False.elim (d p.symm)
  · rw [p]; omega
  · rw [p]; omega
  · rw [p]; omega
  · rw [p] at y; omega
  rw [p] at y; omega

end Ternary.Grouse
