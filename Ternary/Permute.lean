import Ternary.Coarse

/-! Normalize the small-width axis and the pair of optimal slices.
All permutations are explicit adjacent transpositions. -/
namespace Ternary.Support

private def s1 (x : P3) : P3 :=
  (((x.1.1.1, x.1.2.1), (x.1.1.2, x.1.2.2)),
   ((x.2.1.1, x.2.2.1), (x.2.1.2, x.2.2.2)))

private def s2 (x : P3) : P3 :=
  ((x.1.1,x.2.1),(x.1.2,x.2.2))

private def t1 (p : P4) : P4 := (s1 p.1, s1 p.2)
private def t2 (p : P4) : P4 := (s2 p.1, s2 p.2)
private def t3 (p : P4) : P4 := ((p.1.1,p.2.1),(p.1.2,p.2.2))

private theorem dims1 (x : P3) :
    c31 (s1 x) = c31 x ∧ c32 (s1 x) = c32 x ∧ size3 (s1 x) = size3 x := by
  simp only [size3, c30,c31,c32,c33,s1,  Nat.add_comm, Nat.add_left_comm, and_self]

private theorem row1 {x : P3} (h : row x) : row (s1 x) := by
  rcases h with ⟨v,l,u,y,hx,hz⟩
  obtain ⟨a,b,c⟩ := dims1 x
  simp only [row,rigidP,a,b,c]
  refine ⟨v,l,u,y,?_,?_⟩
  · intro hv
    rcases hx hv with rfl|rfl|rfl <;> decide
  · intro hw
    obtain ⟨p,q,r⟩ := hz hw
    exact ⟨q,p,r⟩

private theorem flipFlags1 {a b x y z : P3} (h : flags3 a b x y z) :
    flags3 (s1 a) (s1 b) (s1 x) (s1 y) (s1 z) := by
  simpa only [flags3, s1, and_assoc, and_comm, and_left_comm] using h

private theorem adm1 {a b : P3} (h : admissible a b) : admissible (s1 a) (s1 b) := by
  obtain ⟨x,y,z,hx,hy,hz,hf⟩ := h
  exact ⟨_, _, _, row1 hx, row1 hy, row1 hz, flipFlags1 hf⟩

private theorem dims2 (x : P3) :
    c31 (s2 x) = c31 x ∧ c32 (s2 x) = c32 x ∧ size3 (s2 x) = size3 x := by
  simp only [size3, c30,c31,c32,c33,s2,  Nat.add_comm, Nat.add_left_comm, and_self]

private theorem row2 {x : P3} (h : row x) : row (s2 x) := by
  rcases h with ⟨v,l,u,y,hx,hz⟩
  obtain ⟨a,b,c⟩ := dims2 x
  simp only [row,rigidP,a,b,c]
  refine ⟨v,l,u,y,?_,?_⟩
  · intro hv
    rcases hx hv with rfl|rfl|rfl <;> decide
  · intro hw
    obtain ⟨p,q,r⟩ := hz hw
    exact ⟨p,r,q⟩

private theorem flipFlags2 {a b x y z : P3} (h : flags3 a b x y z) :
    flags3 (s2 a) (s2 b) (s2 x) (s2 y) (s2 z) := by
  simpa only [flags3, s2, and_assoc, and_comm, and_left_comm] using h

private theorem adm2 {a b : P3} (h : admissible a b) : admissible (s2 a) (s2 b) := by
  obtain ⟨x,y,z,hx,hy,hz,hf⟩ := h
  exact ⟨_, _, _, row2 hx, row2 hy, row2 hz, flipFlags2 hf⟩

private theorem loose1 {p : P4} (h : loose p) : loose (t1 p) := by
  obtain ⟨v,w,q,r,l,n,k,f,g,j,u⟩ := h
  have ide : c41 (t1 p) = c41 p ∧ c42 (t1 p) = c42 p ∧ c43 (t1 p) = c43 p := by
    simp only [t1,s1, c41,c42,c43,Nat.add_comm,Nat.add_left_comm,and_self]
  simp only [loose,ide.1,ide.2.1,ide.2.2]
  exact ⟨v,w,q,r,l,n,k,g,f,adm1 j,adm1 u⟩

private theorem loose2 {p : P4} (h : loose p) : loose (t2 p) := by
  obtain ⟨v,w,q,r,l,n,k,f,g,j,u⟩ := h
  have ide : c41 (t2 p) = c41 p ∧ c42 (t2 p) = c42 p ∧ c43 (t2 p) = c43 p := by
    simp only [t2,s2, c41,c42,c43,Nat.add_comm,Nat.add_left_comm,and_self]
  simp only [loose,ide.1,ide.2.1,ide.2.2]
  exact ⟨v,w,q,r,l,n,k,adm1 f,j,g,adm2 u⟩

private theorem loose3 {p : P4} (h : loose p) : loose (t3 p) := by
  obtain ⟨v,w,q,r,l,n,k,f,g,j,u⟩ := h
  have ide : c41 (t3 p) = c41 p ∧ c42 (t3 p) = c42 p ∧ c43 (t3 p) = c43 p := by
    simp only [t3,c41,c42,c43,Nat.add_comm,Nat.add_left_comm,and_self]
  simp only [loose,ide.1,ide.2.1,ide.2.2]
  exact ⟨v,w,q,r,l,n,k,adm2 f,adm2 g,u,j⟩

private theorem total_width {a b c d e : Nat}
    (v : a+2*b+4*c+8*d+16*e=162) (s : a+b+c+d+e=21)
    (_t : 162≤9*a+12*b+13*c+9*d)
    (u : 162≤9*a+12*b+12*c+10*d)
    (w : 12≤2*a+2*b+c) (g : 6≤3*a+2*b) (n : b<9) :
    4*a+5*b+6*c+7*d+8*e ≤ 139 := by omega

private theorem small_width {p : P4} (h : loose p) :
    width (l400 p) (l401 p) ≤ 34 ∨ width (l410 p) (l411 p) ≤ 34 ∨
    width (l420 p) (l421 p) ≤ 34 ∨ width (l430 p) (l431 p) ≤ 34 := by
  obtain ⟨v,s,t,u,w,g,n,_⟩ := h
  have hb := total_width v s t u w g n
  clear v s t u w g n
  have hh {a b c d : Nat} (hw : a+b+c+d≤139) :
      a≤34 ∨ b≤34 ∨ c≤34 ∨ d≤34 := by omega
  apply hh
  refine Nat.le_trans (Nat.le_of_eq ?_) hb
  simp only [width,size3,c30,c31,c32,c33,c40,c41,c42,c43,c44,
    l400,l401,l410,l411,l420,l421,l430,l431]
  grind

private theorem small_last {p : P4} (h : loose p) :
    ∃ a b, loose (a,b) ∧ width a b ≤ 34 := by
  rcases small_width h with k|k|k|k
  · exact ⟨_, _, loose3 (loose2 (loose1 h)), k⟩
  · exact ⟨_, _, loose3 (loose2 h), k⟩
  · exact ⟨_, _, loose3 h, k⟩
  · exact ⟨p.1,p.2,h,k⟩

set_option maxHeartbeats 1000000 in
theorem canonical {p : P4} (h : loose p) :
    ∃ a b z : P3, loose (a,b) ∧ row z ∧ size3 z ≤ 12 ∧
        (flags3 a b star1 star1 z ∨ flags3 a b star1 star2 z) := by
  obtain ⟨a,b,hab,hsmall⟩ := small_last h
  have proj : admissible a b := hab.2.2.2.2.2.2.2.2.2.2
  obtain ⟨x,y,z,hx,hy,hz,hf,hxy,hyz⟩ := sorted_rows proj
  have he := flags_width hf
  have ha := hx.2.1
  have ww : size3 x + size3 y + size3 z ≤ 34 := by rwa [← he]
  have sizes {r s t : Nat} (e : 11 ≤ r) (f : r ≤ s) (g : s ≤ t) (h : r+s+t ≤ 34) :
      r = 11 ∧ s = 11 ∧ t ≤ 12 := by omega
  obtain ⟨ux,uy,uz⟩ := sizes ha hxy hyz ww
  have u1 := hx.2.2.2.2.1 ux
  have u2 := hy.2.2.2.2.1 uy
  rcases u1 with rfl|rfl|rfl <;> rcases u2 with rfl|rfl|rfl
  · exact ⟨a, b, z, hab, hz,
      uz, .inl hf⟩
  · exact ⟨a, b, z, hab, hz,
      uz, .inr hf⟩
  · exact ⟨(s2 a), (s2 b), (s2 z), (loose2 hab), (row2 hz),
      by simpa only [(dims2 _).2.2] using uz, .inr (flipFlags2 hf)⟩
  · exact ⟨(s1 a), (s1 b), (s1 z), (loose1 hab), (row1 hz),
      by simpa only [(dims1 _).2.2] using uz, .inr (flipFlags1 hf)⟩
  · exact ⟨(s1 a), (s1 b), (s1 z), (loose1 hab), (row1 hz),
      by simpa only [(dims1 _).2.2] using uz, .inl (flipFlags1 hf)⟩
  · exact ⟨(s2 (s1 a)), (s2 (s1 b)), (s2 (s1 z)), (loose2 (loose1 hab)), (row2 (row1 hz)),
      by simpa only [(dims1 _).2.2, (dims2 _).2.2] using uz, .inr (flipFlags2 (flipFlags1 hf))⟩
  · exact ⟨(s1 (s2 a)), (s1 (s2 b)), (s1 (s2 z)), (loose1 (loose2 hab)), (row1 (row2 hz)),
      by simpa only [(dims2 _).2.2, (dims1 _).2.2] using uz, .inr (flipFlags1 (flipFlags2 hf))⟩
  · exact ⟨(s2 (s1 (s2 a))), (s2 (s1 (s2 b))), (s2 (s1 (s2 z))), (loose2 (loose1 (loose2 hab))), (row2 (row1 (row2 hz))),
      by simpa only [(dims2 _).2.2, (dims1 _).2.2] using uz, .inr (flipFlags2 (flipFlags1 (flipFlags2 hf)))⟩
  · exact ⟨(s1 (s2 a)), (s1 (s2 b)), (s1 (s2 z)), (loose1 (loose2 hab)), (row1 (row2 hz)),
      by simpa only [(dims2 _).2.2, (dims1 _).2.2] using uz, .inl (flipFlags1 (flipFlags2 hf))⟩

end Ternary.Support
