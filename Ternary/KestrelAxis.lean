import Ternary.KestrelView
import Ternary.KestrelChoose

/-! Projecting each box onto the two selected letters on every axis. -/
namespace Ternary.Kestrel
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Violet Willow
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {L : List (Box 6)} {s t j a b c : I} {u v w : Letter} {o : I → Letter} {q : Bool}

theorem flipSix (h : Six s t j a b c) : Six a b c s t j := by
  obtain ⟨st,sj,sa,sb,sc,tj,ta,tb,tc,ja,jb,jc,ab,ac,bc,all⟩ := h
  refine ⟨ab,ac,sa.symm,ta.symm,ja.symm,bc,sb.symm,tb.symm,
    jb.symm,sc.symm,tc.symm,jc.symm,st,sj,tj,?_⟩
  intro d
  rcases all d with e|e|e|e|e|e <;> simp [e]

theorem cycleSix (h : Six s t j a b c) : Six t j s a b c := by
  obtain ⟨st,sj,sa,sb,sc,tj,ta,tb,tc,ja,jb,jc,ab,ac,bc,all⟩ := h
  refine ⟨tj,st.symm,ta,tb,tc,sj.symm,ja,jb,
    jc,sa,sb,sc,ab,ac,bc,?_⟩
  intro d
  rcases all d with e|e|e|e|e|e <;> simp [e]

theorem backSix (h : Six s t j a b c) : Six s t j b c a := by
  obtain ⟨st,sj,sa,sb,sc,tj,ta,tb,tc,ja,jb,jc,ab,ac,bc,all⟩ := h
  refine ⟨st,sj,sb,sc,sa,tj,tb,tc,
    ta,jb,jc,ja,bc,ab.symm,ac.symm,?_⟩
  intro d
  rcases all d with e|e|e|e|e|e <;> simp [e]

theorem rearSix (h : Six s t j a b c) : Six s t j c a b := by
  obtain ⟨st,sj,sa,sb,sc,tj,ta,tb,tc,ja,jb,jc,ab,ac,bc,all⟩ := h
  refine ⟨st,sj,sc,sa,sb,tj,tc,ta,
    tb,jc,ja,jb,ac.symm,bc.symm,ab,?_⟩
  intro d
  rcases all d with e|e|e|e|e|e <;> simp [e]

def chosen (o : I → Letter) (s : I) (x : Box 6) :=
  sum3 (fun u => if u≠o s then ht x s u else 0)
def selected (o : I → Letter) (s : I) (u : Letter) := if u=o s then 0 else 1
def spare (o : I → Letter) (s : I) (x : Box 6) := ht x s (o s)

theorem choose_split (o : I → Letter) (s : I) (x : Box 6) :
    chosen o s x + spare o s x = 1 + bit x s := by
  rw [← hit_sum]
  unfold chosen spare sum3
  rcases three_letters (o s) with h|h|h <;> rw [h] <;> simp <;> omega

theorem spare_le (o : I → Letter) (s : I) (x : Box 6) : spare o s x ≤ 1 :=
  (hit_cases x s (o s)).elim (fun h => Nat.le_trans (Nat.le_of_eq h) (by decide)) Nat.le_of_eq

theorem choose_le (o : I → Letter) (s : I) (x : Box 6) :
    bit x s ≤ chosen o s x ∧ chosen o s x ≤ 1+bit x s := by
  have := choose_split o s x; have := spare_le o s x; omega

theorem meet (x : Box 6) (b : bit x s=1) (o : I → Letter) :
    ∃ v, v≠o s ∧ ht x s v=1 := by
  have g := hit_sum x s
  obtain ⟨v,w,d,e,r⟩ := Sora.other (o s)
  rw [Sora.perm3 _ d e r] at g
  have := hit_cases x s (o s)
  have := hit_cases x s w
  rcases hit_cases x s v with p|p
  · exact ⟨w,e,by omega⟩
  exact ⟨v,d,p⟩

theorem choose_cost {f : Weight} {n : Nat}
    (e : ∀ u, u≠o s → cutFee L s u f = n) :
    total L (fun x => chosen o s x * f x) = 2*n := by
  obtain ⟨v,w,d,r,nw⟩ := Sora.other (o s)
  have p (x : Box 6) : chosen o s x = ht x s v + ht x s w := by
    unfold chosen; rw [Sora.perm3 _ d r nw]; simp [d,r]
  simp only [p,Nat.add_mul,total_plus]
  change cutFee L s v f + cutFee L s w f = _
  rw [e v d,e w r]; omega

theorem bits (x : Box 6) (s : I) : bit x s ≤ 1 := by
  have := bitTwo x s; omega

theorem front_pow (x : Box 6) (s t j : I) :
    2^front s t j x = (1+bit x s)*((1+bit x t)*(1+bit x j)) := by
  have r (k) : 2^bit x k = 1+bit x k := by rcases bitTwo x k with e|e <;> rw [e] <;> rfl
  rw [front,Nat.pow_add,Nat.pow_add,r,r,r,Nat.mul_assoc]

theorem front_cost (h : Block L o q s t j) :
    372 ≤ 3*L.length + total L (front s t j) := by
  have f := h.cost
  simp only [depth_eq,← total_plus] at f
  rw [← total_const,← total_plus]
  apply Nat.le_trans f; apply total_le
  intro x _
  unfold front; omega

end Ternary.Kestrel
