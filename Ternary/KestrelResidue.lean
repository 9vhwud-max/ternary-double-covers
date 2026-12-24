import Ternary.KestrelShare

/-! Unpaid volume in each transverse cut is coupled to the bridges modulo four. -/
namespace Ternary.Kestrel
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Violet Willow
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {L : List (Box 6)} {s t j a b c : I} {u v w : Letter} {o : I → Letter} {q : Bool}

def sideExtra (s t j a : I) (i : Letter) : Weight :=
  fun x => ht x a i * (2^(back s t j x-bit x a) * extra s t j x)
def outside (L : List (Box 6)) (o : I → Letter) (s t j a : I) (i : Letter) :=
  atZero L o s t j (sideExtra s t j a i)

theorem Pin.decompose (p : Pin L o s t j u v w a b c) (i : Letter)
    {x : Box 6} (e : x∈L) :
    ht x a i * 2^(back s t j x-bit x a) =
      stripe s t j a i x + onR s t j a i x + sideExtra s t j a i x +
      4*(ht x a i * (joinR s t j 2 x + rk s t j 3 x)) := by
  obtain ⟨y0,y3⟩ := mark_axis p.axes x
  rcases low_cases p.block e with ⟨r,c0,l0⟩|⟨_,r,c0,l0⟩|⟨d,y,c0,l0,z⟩
  · simp [stripe,onR,sideExtra,joinR,extra,branch,rk,mark,r,c0,l0,y3 r,Nat.mul_comm]
  · simp [stripe,onR,sideExtra,joinR,extra,branch,rk,mark,r,c0,l0,y0 r]
  have m : back s t j x≠3 := by omega
  rcases (show front s t j x=0 ∨ front s t j x=1 by omega) with f|f
  · simp [stripe,onR,sideExtra,joinR,extra,branch,rk,mark,m,f,l0,c0]
  have b1 : branch s t j x≠0 := by simp [branch,mark,f,l0]
  have g := p.pass e b1
  rcases (branch_mark p.block e b1).2.2.2 with r|r
  · simp [stripe,onR,sideExtra,joinR,extra,branch,rk,mark,r,f,c0,l0,g.1 r]
  simp [stripe,onR,sideExtra,joinR,extra,branch,rk,mark,r,f,c0,l0,g.2 r,Nat.mul_comm]

theorem Pin.mod4 (p : Pin L o s t j u v w a b c) (i : Letter) :
    ∃ k, share L s t j a i + outside L o s t j a i + 4*k = 16 := by
  let g : Weight := fun x => ht x a i * (joinR s t j 2 x + rk s t j 3 x)
  have d := p.axes
  obtain ⟨st,sj,sa,_,_,tj,ta,_,_,ja,_⟩ := d
  have z := view4 p.block.cov st sj tj sa ta ja (o s) (o t) (o j) i
  have n : atZero L o s t j (stripe s t j a i) + atZero L o s t j (onR s t j a i) +
      outside L o s t j a i + 4*atZero L o s t j g = 18 := by
    unfold outside atZero
    simp only [← cell_scale,← cell_add]
    refine Eq.trans (cell_eq ?_) z
    exact fun _ q _ _ _ => (p.decompose i q).symm
  have e : atZero L o s t j (onR s t j a i)=share L s t j a i := by
    have y := total_mid p.block (fun x => ht x a i * rk s t j 1 x)
    simp only [Nat.mul_assoc] at y; exact y
  rw [centre_stripe p.block p.small p.axes i,e] at n
  exact ⟨atZero L o s t j g,by omega⟩

theorem Pin.out_sum (p : Pin L o s t j u v w a b c) :
    sum3 (outside L o s t j a)=remainder L o s t j := by
  unfold remainder atZero
  change sum3 (fun i => slotSum L s t j (o s) (o t) (o j) a i
    (fun x => 2^(back s t j x-bit x a) * extra s t j x)) = _
  rw [slices]; apply cell_eq; intro x _ _ _ _
  have y : bit x a ≤ back s t j x := by rw [back_eq p.axes]; omega
  have e : bit x a + (back s t j x-bit x a)=back s t j x := by omega
  have g : 1+bit x a = 2^bit x a := by rcases bitTwo x a with r|r <;> rw [r]
  simp only [extraV,g,← Nat.mul_assoc,← Nat.pow_add,e]

end Ternary.Kestrel
