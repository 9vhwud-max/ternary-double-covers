import Ternary.VioletSignal

/-! Every minimum slice gives the same label across its three transversal sections. -/
namespace Ternary.Violet
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {L : List (Box 6)} {s t b c i j : I} {u v : Letter} {p q : Tint}

def Link (L : List (Box 6)) (s : I) (u : Letter) (t : I) (q : Tint) :=
  ∀ v, sees (inspect L s u t v) s t q

theorem Link.align (x : Link L s u t p) (y : Link L t v s q) : p=q := by
  have e : inspect L s u t v = inspect L t v s u := funext (exchange L s u t v)
  have d := y u
  rw [← e] at d
  exact agree (x v) d

theorem Frame.hub (p : Frame L s u t b c i j) (h : Double L) :
    Link L s u c .hub := centre p h

theorem Frame.main (p : Frame L s u t b c i j) (h : Double L) :
    Link L s u i (.main j) := by
  obtain ⟨_,_,_,_,sj,_,_,_,_,_,_,_,_,_,ij,_⟩ := p.sep
  intro v
  obtain ⟨z,n,w,e⟩ := right p h v
  exact ⟨z,n,sj,ij,w,e⟩

theorem Frame.side (p : Frame L s u t b c i j) (h : Double L) :
    Link L s u t (.side b c) := by
  obtain ⟨_,sb,sc,_,_,tb,tc,_,_,bc,_,_,_,_,_,all⟩ := p.sep
  intro v
  obtain ⟨z,x,y,w⟩ := left_low p h v
  refine ⟨z,?_,sb,tb,sc,tc,bc,?_,?_,end_c p v,?_⟩
  · rcases w with r|r <;> omega
  · rcases w with r|r <;> omega
  · intro k a d e
    rcases all k with rfl|rfl|rfl|rfl|rfl|rfl <;> first | rfl | contradiction | (rcases w with w|w <;> omega)
  · intro k a d e f
    rcases all k with E|E|E|E|E|E
    · exact False.elim (a E.symm)
    · exact False.elim (d E.symm)
    · exact False.elim (e E.symm)
    · exact E
    · rw [E] at f; exact False.elim (far_i p h v f)
    · rw [E] at f; exact False.elim (far_i p.ij h v f)

def Minimum (L : List (Box 6)) (s : I) (u : Letter) := (restrictList L s u).length=41
def Ready (L : List (Box 6)) (s : I) := ∃ u, Minimum L s u
def Full (L : List (Box 6)) (s : I) := ∀ u, Minimum L s u

theorem linked (h : Double L) (r : Minimum L s u) (ne : s ≠ t) :
    ∃ q, Link L s u t q := by
  obtain ⟨a,b,c,i,j,w⟩ := frame_of_minimum h r
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,all⟩ := w.sep
  rcases all t with rt|rt|rt|rt|rt|rt
  · exact False.elim (ne rt.symm)
  · rw [rt]; exact ⟨_,w.side h⟩
  · rw [rt]; exact ⟨_,w.ab.side h⟩
  · rw [rt]; exact ⟨_,w.hub h⟩
  · rw [rt]; exact ⟨_,w.main h⟩
  · rw [rt]; exact ⟨_,w.ij.main h⟩

end Ternary.Violet
