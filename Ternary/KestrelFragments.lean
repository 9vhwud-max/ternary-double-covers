import Ternary.KestrelStripe

/-! Separate rank-one and rank-two bridges from boxes confined to the unselected point. -/
namespace Ternary.Kestrel
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Violet Willow
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {L : List (Box 6)} {s t j a b c : I} {u v w : Letter} {o : I → Letter} {q : Bool}

/-- One joint instance. In particular all of its margins have the same
unselected letter on every front axis and the same transverse coordinate. -/
structure Pin (L : List (Box 6)) (o : I → Letter) (s t j : I)
    (u v w : Letter) (a b c : I) : Prop where
  block : Block L o true s t j
  small : Remains L o s t j
  one : deg o s t j u v w=1
  weak : Kestrel.weak L s t j u v w=1
  axes : Six s t j a b c
  law : Correct L s t j u v w a

theorem final_pin (h : Block L o true s t j) (m : L.length≤80) :
    ∃ u v w a b c, Pin L o s t j u v w a b c := by
  have g := narrow h m
  obtain ⟨u,v,w,n,p⟩ := first_weak g
  obtain ⟨a,b,c,d,r⟩ := correct_exists h (show 0 < deg o s t j u v w by omega)
  exact ⟨u,v,w,a,b,c,h,g,n,p,d,r⟩

def joinR (s t j : I) (k : Nat) : Weight := fun x => rk s t j k x * branch s t j x
def extra (s t j : I) : Weight := fun x => mark (front s t j x) 0 * low s t j x
def extraV (s t j : I) : Weight := fun x => 2^back s t j x * extra s t j x
def onR (s t j a : I) (i : Letter) : Weight := fun x => ht x a i * joinR s t j 1 x
def remainder (L : List (Box 6)) (o : I → Letter) (s t j : I) :=
  atZero L o s t j (extraV s t j)
def fragments (L : List (Box 6)) (s t j : I) (k : Nat) := total L (joinR s t j k)
def share (L : List (Box 6)) (s t j a : I) (i : Letter) := total L (onR s t j a i)

theorem low_split (h : Block L o true s t j) {x : Box 6} (p : x ∈ L) :
    low s t j x = branch s t j x + extra s t j x ∧
    branch s t j x = joinR s t j 1 x + joinR s t j 2 x ∧
    lvol s t j x = 2*joinR s t j 1 x + 4*joinR s t j 2 x + extraV s t j x ∧
    extraV s t j x ≤ 4*extra s t j x := by
  by_cases z : low s t j x=0
  · simp [extraV,extra,joinR,branch,lvol,z]
  obtain ⟨f,a,b,c⟩ := low_mark h p z
  rcases (show front s t j x=0 ∨ front s t j x=1 by omega) with e|e
  · have y : 2^back s t j x ≤ 4 := Nat.pow_le_pow_right (by decide) b
    simp [extraV,extra,joinR,branch,lvol,f,e,mark,y]
  rcases c e with y|y <;> simp [extraV,extra,joinR,branch,lvol,f,e,rk,mark,y]

theorem budget_R (h : Block L o true s t j) :
    total L (branch s t j)=fragments L s t j 1+fragments L s t j 2 ∧
    funds L o s t j=2*fragments L s t j 1+4*fragments L s t j 2+remainder L o s t j ∧
    remainder L o s t j + 4*total L (branch s t j) ≤ 4*units L o s t j := by
  have m0 := total_mid h (fun _ => 1)
  simp only [Nat.one_mul] at m0
  have m (k) : atZero L o s t j (joinR s t j k)=fragments L s t j k :=
    total_mid h (rk s t j k)
  have y : units L o s t j = total L (branch s t j)+atZero L o s t j (extra s t j) := by
    rw [← m0]; unfold units atZero
    rw [← cell_add]; exact cell_eq (fun _ p _ _ _ => (low_split h p).1)
  refine ⟨?_,?_,?_⟩
  · unfold fragments; rw [← total_plus]; exact Sora.same (fun _ p => (low_split h p).2.1)
  · rw [← m 1,← m 2]; unfold funds remainder atZero
    simp only [← cell_scale,← cell_add]
    exact cell_eq (fun _ p _ _ _ => (low_split h p).2.2.1)
  · have v : remainder L o s t j ≤ 4*atZero L o s t j (extra s t j) := by
      unfold remainder atZero; rw [← cell_scale]
      exact cell_le (fun _ p _ _ _ => (low_split h p).2.2.2)
    omega

end Ternary.Kestrel
