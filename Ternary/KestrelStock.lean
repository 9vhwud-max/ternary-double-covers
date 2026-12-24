import Ternary.KestrelFour

/-! Partition the occurrence list before pooling any of its projections. -/
namespace Ternary.Kestrel
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Violet Willow
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {L : List (Box 6)} {s t j a b c : I} {u v w : Letter} {o : I → Letter} {q : Bool}

def lvol (s t j : I) : Weight := fun x => 2^back s t j x * low s t j x
def branch (s t j : I) : Weight := fun x => mark (front s t j x) 1 * low s t j x
def funds (L : List (Box 6)) (o : I → Letter) (s t j : I) :=
  atZero L o s t j (lvol s t j)
def units (L : List (Box 6)) (o : I → Letter) (s t j : I) :=
  atZero L o s t j (low s t j)
def root (L : List (Box 6)) (o : I → Letter) (s t j : I) :=
  atZero L o s t j (core s t j)

theorem low_cases (h : Block L o true s t j) {x : Box 6} (p : x ∈ L) :
    (back s t j x=3 ∧ core s t j x=0 ∧ low s t j x=0) ∨
    (front s t j x=3 ∧ back s t j x=0 ∧ core s t j x=1 ∧ low s t j x=0) ∨
    (front s t j x≤1 ∧ back s t j x≤2 ∧ core s t j x=0 ∧ low s t j x=1 ∧
      (back s t j x=0 → front s t j x=0)) := by
  obtain ⟨a,b,c,z⟩ := h.axes
  have f := back_cap z x
  by_cases m : back s t j x=3
  · exact Or.inl ⟨m, by simp [core,rk,mark,m],by simp [low,m]⟩
  right
  by_cases d : core s t j x=0
  · right
    obtain ⟨i,j1⟩ := J_support h p
    have l : back s t j x=0 → front s t j x=0 := by
      intro y
      rcases i y with u|u
      · exact u
      simp [core,heavy,rk,mark,y,u] at d
    refine ⟨by omega,by omega,d,?_,l⟩
    simp [low,d,show back s t j x<3 by omega]
  obtain ⟨n,k,b1⟩ := core_flag x d
  exact .inl ⟨n,k,b1,by simp [low,b1]⟩

theorem low_mark (h : Block L o true s t j) {x : Box 6} (p : x ∈ L)
    (m : low s t j x≠0) :
    low s t j x=1 ∧ front s t j x≤1 ∧ back s t j x≤2 ∧
    (front s t j x=1 → back s t j x=1 ∨ back s t j x=2) := by
  rcases low_cases h p with ⟨_,_,r⟩|⟨_,_,_,r⟩|⟨e,k,_,l,g⟩ <;> omega

theorem branch_mark (h : Block L o true s t j) {x : Box 6} (p : x ∈ L)
    (m : branch s t j x≠0) :
    branch s t j x=1 ∧ low s t j x=1 ∧ front s t j x=1 ∧
    (back s t j x=1 ∨ back s t j x=2) := by
  have l : low s t j x≠0 := by intro r; simp [branch,r] at m
  obtain ⟨u,_,_,g⟩ := low_mark h p l
  have e : front s t j x=1 := by
    by_cases z : front s t j x=1
    · exact z
    simp [branch,mark,z] at m
  exact ⟨by simp [branch,mark,u,e],u,e,g e⟩

theorem stock_one (h : Block L o true s t j) {x : Box 6} (p : x ∈ L) :
    core s t j x + low s t j x = rk s t j 0 x + rk s t j 1 x + rk s t j 2 x ∧
    core s t j x + lvol s t j x = rk s t j 0 x + 2*rk s t j 1 x + 4*rk s t j 2 x := by
  rcases low_cases h p with ⟨r,c0,l0⟩|⟨_,r,c0,l0⟩|⟨_,e,c0,l0,_⟩
  · simp [lvol,rk,mark,r,c0,l0]
  · simp [lvol,rk,mark,r,c0,l0]
  rcases (show back s t j x=0 ∨ back s t j x=1 ∨ back s t j x=2 by omega) with r|r|r <;>
    simp [lvol,rk,mark,r,c0,l0]

theorem stock_cell (h : Block L o true s t j) (u v w : Letter) :
    cell L s t j u v w (core s t j) + cell L s t j u v w (low s t j) =
      count L s t j 0 u v w + count L s t j 1 u v w + count L s t j 2 u v w ∧
    cell L s t j u v w (core s t j) + cell L s t j u v w (lvol s t j) =
      count L s t j 0 u v w + 2*count L s t j 1 u v w + 4*count L s t j 2 u v w := by
  unfold count
  simp only [← cell_scale,← cell_add]
  exact ⟨cell_eq (fun _ p _ _ _ => (stock_one h p).1),
    cell_eq (fun _ p _ _ _ => (stock_one h p).2)⟩

theorem stock_zero (h : Block L o true s t j) :
    ∃ k, root L o s t j + funds L o s t j + 8*k=54 ∧
          11 ≤ root L o s t j + units L o s t j + k := by
  obtain ⟨a,b,c,z⟩ := h.axes
  have r := volume3 h.cov z (o s) (o t) (o j)
  have p := stock_cell h (o s) (o t) (o j)
  refine ⟨count L s t j 3 (o s) (o t) (o j),?_⟩
  unfold root funds units atZero; omega

end Ternary.Kestrel
