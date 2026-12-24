import Ternary.KestrelTouch

/-! One tariff for all six planes, using the actual incidences of high and low boxes. -/
namespace Ternary.Kestrel
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Violet Willow
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {L : List (Box 6)} {s t j a b c : I} {u v w : Letter} {o : I → Letter} {q : Bool}

def zeroPass (s t j : I) : Weight :=
  fun x => mark (bit x t+bit x j) 0 * rk s t j 3 x
def rent (o : I → Letter) (s t j : I) : Weight :=
  fun x => chosen o s x * zeroPass s t j x + chosen o t x * zeroPass t j s x +
    chosen o j x * zeroPass j s t x

theorem pass4 (f : Slot L true s t j u) : cutFee L s u (zeroPass s t j)=4 := by
  obtain ⟨a,b,c,g⟩ := f
  have e := g.cost (fun a b c t j => mark (t+j) 0 * mark (a+b+c) 3)
  simp only [zeroPass,cutFee,rk,J_back g]
  exact e

theorem rent24 (h : Block L o true s t j) : total L (rent o s t j) = 24 := by
  have k {i l m : I} (w : Block L o true i l m) :
      total L (fun x => chosen o i x * zeroPass i l m x) = 8 :=
    choose_cost (n:=4) (o:=o) (s:=i) (fun _ n => pass4 (w.fst _ n))
  unfold rent; rw [total_plus,total_plus,k h,k h.rot,k h.rot.rot]

theorem rent_off (o : I → Letter) (s t j : I) (x : Box 6) (z : back s t j x ≠ 3) :
    rent o s t j x=0 := by
  simp only [rent,zeroPass,← rk_rot t j s,← rk_rot s t j]
  simp [rk,mark,z]

theorem rent_on (o : I → Letter) (s t j : I) (x : Box 6) (z : back s t j x = 3) :
    4*front s t j x + rent o s t j x ≤ 4 + 2^front s t j x := by
  have g := (choose_le o s x).2; have k := (choose_le o t x).2; have p := (choose_le o j x).2
  simp only [rent,zeroPass,← rk_rot t j s,← rk_rot s t j]
  rcases bitTwo x s with e|e <;> rcases bitTwo x t with f|f <;> rcases bitTwo x j with l|l <;>
    simp [front,e,f,l,rk,mark,z] at g k p ⊢ <;> omega

theorem tariff (h : Block L o true s t j) {x : Box 6} (p : x ∈ L) :
    32 * front s t j x + 8 * rent o s t j x + 32 * low s t j x +
      2^front s t j x * lvol s t j x ≤
    32 + 2^front s t j x * 2^back s t j x + 56 * core s t j x + 32 * branch s t j x := by
  rcases low_cases h p with ⟨z,c,d⟩|⟨f,z,c,d⟩|⟨f,z,c,d,_⟩
  · have := rent_on o s t j x z
    simp [lvol,d,z,c,branch]; omega
  · simp [rent_off o s t j x (by omega),lvol,d,z,c,branch,f,mark]
  · have m := rent_off o s t j x (by omega)
    rcases (show front s t j x=0 ∨ front s t j x=1 by omega) with u|u <;>
      simp [m,lvol,d,c,branch,u,mark] <;> omega

/-- A joint six-plane inequality. Full-rear boxes pay their own rent,
and all other positions have an exact price. -/
theorem deficit (h : Block L o true s t j) (m : L.length≤80) :
    398 + 32*units L o s t j + 246*num L o s t j + funds L o s t j ≤
    56*total L (core s t j) + 64*total L (branch s t j) := by
  obtain ⟨a,b,c,d⟩ := h.axes
  have e := cap_total L (fun x p => tariff h p)
  simp only [total_plus,total_const,total_scale,rent24 h,vol3_rk h.cov d] at e
  have := front_cost h
  have := pool_low h
  omega

end Ternary.Kestrel
