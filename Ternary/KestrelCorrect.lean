import Ternary.KestrelNarrow

/-! Choose the same transverse coordinate for all small ranks at a marked point. -/
namespace Ternary.Kestrel
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Violet Willow
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {L : List (Box 6)} {s t j a b c : I} {u v w : Letter} {o : I → Letter} {q : Bool}

theorem J_order (h : Six s t j a b c) : Six s b c a t j := by
  obtain ⟨st,sj,sa,sb,sc,tj,ta,tb,tc,ja,jb,jc,ab,ac,bc,all⟩ := h
  refine ⟨sb,sc,sa,st,sj,bc,ab.symm,tb.symm,
    jb.symm,ac.symm,tc.symm,jc.symm,ta.symm,ja.symm,tj,?_⟩
  intro d
  rcases all d with e|e|e|e|e|e <;> simp [e]

def Correct (L : List (Box 6)) (s t j : I) (u v w : Letter) (a : I) :=
  ∀ x ∈ L, ht x s u=1 → ht x t v=1 → ht x j w=1 →
    (back s t j x=1 → bit x a=1) ∧ (back s t j x=2 → bit x a=0)

theorem Correct.turn (p : Correct L t j s v w u a) : Correct L s t j u v w a := by
  intro x d i k l; rw [back_rot s t j]; exact p x d k l i

theorem correct_first (h : Block L o true s t j) (e : u ≠ o s) (v w : Letter) :
    ∃ a b c, Six s t j a b c ∧ Correct L s t j u v w a := by
  obtain ⟨b,c,a,f⟩ := h.fst u e
  refine ⟨a,b,c,J_order f.sep,?_⟩
  intro x p i _ _
  have k := J_flags f p i
  exact ⟨fun y => (k.2.1 y).1,fun y => (k.2.2 y).1⟩

theorem correct_exists (h : Block L o true s t j) (e : 0 < deg o s t j u v w) :
    ∃ a b c, Six s t j a b c ∧ Correct L s t j u v w a := by
  rcases (deg_pos _ _ _ _ _ _ _).mp e with i|i|i
  · exact correct_first h i v w
  · obtain ⟨a,b,c,z,r⟩ := correct_first h.rot i w u
    exact ⟨a,b,c,cycleSix (cycleSix z),r.turn⟩
  obtain ⟨a,b,c,z,r⟩ := correct_first h.rot.rot i u v
  exact ⟨a,b,c,cycleSix z,r.turn.turn⟩

theorem missing_rank {k : Nat} (r : count L s t j k u v w=0)
    {x : Box 6} (p : x∈L) (i : ht x s u=1) (m : ht x t v=1) (n : ht x j w=1) :
    back s t j x≠k := by
  intro d
  have y := term_cell p i m n (rk s t j k)
  unfold count at r
  rw [r] at y; simp [rk,mark,d] at y

theorem mark_axis (z : Six s t j a b c) (x : Box 6) :
    (back s t j x=0 → bit x a=0) ∧ (back s t j x=3 → bit x a=1) := by
  rw [back_eq z]
  have := bits x a; have := bits x b; have := bits x c; omega

def slotSum (L : List (Box 6)) (s t j : I) (u v w : Letter)
    (a : I) (i : Letter) (f : Weight) :=
  cell L s t j u v w (fun x => ht x a i * f x)

theorem slices (L : List (Box 6)) (s t j : I) (u v w : Letter) (a : I) (f : Weight) :
    sum3 (fun i => slotSum L s t j u v w a i f) =
    cell L s t j u v w (fun x => (1+bit x a)*f x) := by
  simp only [slotSum,cell,Sora.sum3tot,sum_mul,sum_right,hit_sum]

theorem slice_le {f : Weight} (L : List (Box 6)) (s t j : I) (u v w : Letter)
    (a : I) (i : Letter) :
    slotSum L s t j u v w a i f ≤ cell L s t j u v w f := by
  apply cell_le; intro x _ _ _ _
  rcases hit_cases x a i with r|r <;> simp [r]

end Ternary.Kestrel
