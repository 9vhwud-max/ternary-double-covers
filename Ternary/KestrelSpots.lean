import Ternary.KestrelColumns

/-! A weak point carries all seven low boxes and no point core; six weighted incidences. -/
namespace Ternary.Kestrel
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Violet Willow
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {L : List (Box 6)} {s t j a b c : I} {u v w : Letter} {o : I → Letter} {q : Bool}

def weak (L : List (Box 6)) (s t j : I) (u v w : Letter) :=
  mark (count L s t j 1 u v w) 3
def spots (L : List (Box 6)) (o : I → Letter) (s t j : I) (n : Nat) :=
  layer o s t j n (weak L s t j)
def num (L : List (Box 6)) (o : I → Letter) (s t j : I) :=
  spots L o s t j 1 + spots L o s t j 2 + spots L o s t j 3

theorem weak_rot (L : List (Box 6)) (s t j : I) (u v w : Letter) :
    weak L s t j u v w = weak L t j s v w u := by
  unfold weak; rw [count_rot L s t j]

theorem first_cell (h : Block L o true s t j) (n : u≠o s) (v w : Letter) :
    cell L s t j u v w (core s t j)=count L s t j 0 u v w ∧
    cell L s t j u v w (low s t j)=7*weak L s t j u v w ∧
    count L s t j 1 u v w=3*weak L s t j u v w ∧
    count L s t j 2 u v w=4*weak L s t j u v w ∧
    count L s t j 0 u v w+6*weak L s t j u v w=6 := by
  refine ⟨cell_eq (fun x p i _ _ => (J_seen h p n i).1),?_⟩
  have g : cell L s t j u v w (low s t j) =
      count L s t j 1 u v w + count L s t j 2 u v w := by
    unfold count; rw [← cell_add]
    exact cell_eq (fun x p i _ _ => (J_seen h p n i).2.1)
  have r := J_saturate h n v w
  rcases J_together h.cov (h.fst u n) v w with ⟨a,b⟩|⟨a,b⟩ <;>
    simp [weak,mark,a,b] at r g ⊢ <;> omega

theorem J_cell (h : Block L o true s t j) (n : 0 < deg o s t j u v w) :
    cell L s t j u v w (core s t j)=count L s t j 0 u v w ∧
    cell L s t j u v w (low s t j)=7*weak L s t j u v w ∧
    count L s t j 1 u v w=3*weak L s t j u v w ∧
    count L s t j 2 u v w=4*weak L s t j u v w ∧
    count L s t j 0 u v w+6*weak L s t j u v w=6 := by
  rcases (deg_pos _ _ _ _ _ _ _).mp n with i|i|i
  · exact first_cell h i v w
  · simp only [core_rot s t j,low_rot s t j,cell_rot L s t j,count_rot L s t j,weak_rot L s t j]
    exact first_cell h.rot i w u
  · simp only [core_rot s t j,low_rot s t j,cell_rot L s t j,count_rot L s t j,
      weak_rot L s t j,core_rot t j s,low_rot t j s,cell_rot L t j s,count_rot L t j s,
      weak_rot L t j s]
    exact first_cell h.rot.rot i u v

theorem weak_surface (h : Block L o true s t j) (n : u ≠ o s) :
    surface (weak L s t j u)=1 := by
  have k : count L s t j 1 u = fun v w => 3*weak L s t j u v w :=
    funext (fun v => funext (fun w => (first_cell h n v w).2.2.1))
  have y := (J_planes (h.fst u n)).2.1
  rw [k] at y
  simp only [surface,sum_mul] at y
  unfold surface; omega

theorem cube_rot (f : Net) : cube (fun u v w => f v w u) = cube f := by
  simp only [cube,surface,sum3]; omega

theorem two_weak (h : Block L o true s t j) :
    cube (fun u v w => selected o s u * weak L s t j u v w)=2 := by
  simp only [cube,surface,sum_mul]
  obtain ⟨v,w,p,q,d⟩ := Sora.other (o s)
  rw [Sora.perm3 _ p q d]
  have a := weak_surface h p; have b := weak_surface h q
  unfold surface at a b
  simp [selected,p,q,a,b]

theorem weighted_spots (h : Block L o true s t j) :
    spots L o s t j 1 + 2*spots L o s t j 2 + 3*spots L o s t j 3 = 6 := by
  unfold spots
  rw [← layer_score]
  simp only [deg,Nat.add_mul,cube_add,two_weak h]
  have second : cube (fun u v w => selected o t v * weak L s t j u v w)=2 := by
    simp only [weak_rot L s t j]
    exact (cube_rot (fun v w u => selected o t v*weak L t j s v w u)).trans (two_weak h.rot)
  have third : cube (fun u v w => selected o j w * weak L s t j u v w)=2 := by
    simp only [weak_rot L s t j,weak_rot L t j s]
    refine Eq.trans (cube_rot (fun v w u => selected o j w * weak L j s t w u v)) ?_
    exact (cube_rot (fun w u v => selected o j w * weak L j s t w u v)).trans (two_weak h.rot.rot)
  rw [second,third]

end Ternary.Kestrel
