import Ternary.GrouseFull

/-! The point equation for an arbitrary order of the six axes. -/
namespace Ternary.Blackbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z : Letter}


theorem unit_product (m n : Nat) : m*n=1 ↔ m=1 ∧ n=1 := by
  cases m with
  | zero => simp
  | succ m =>
    cases n with
    | zero => simp
    | succ n =>
      constructor
      · rw [Nat.succ_mul,Nat.mul_succ]; omega
      · rintro ⟨e,f⟩; rw [e,f]

theorem all_columns {d : Nat} (x : Box d) (g : Fin d → Letter) :
    hit x (Cedar.word g) = 1 ↔ ∀ i, (axis x i).hit (g i) = 1 := by
  induction d with
  | zero => exact ⟨fun _ i => Fin.elim0 i,fun _ => rfl⟩
  | succ n ih =>
    change (x.1.hit (g 0) * hit x.2 (Cedar.word fun i : Fin n => g i.succ) = 1) ↔ _
    rw [unit_product,ih]
    exact ⟨fun ⟨a,c⟩ => Fin.cases a c,fun h => ⟨h 0,fun i => h i.succ⟩⟩

theorem binary_hit {d : Nat} (x : Box d) (p : Point d) :
    hit x p=0 ∨ hit x p=1 := by
  induction d with
  | zero => exact .inr rfl
  | succ n ih =>
    have := ih x.2 p.2
    rw [hit]
    cases x.1 <;> simp [Side.hit] <;> grind

def naming (s t j a b : I) (u v w l r z : Letter) (i : I) :=
  if i=s then u else if i=t then v else if i=j then w else if i=a then l
  else if i=b then r else z

theorem ordered_hit (e : Six s t j a b c) (x : Box 6) (u v w l r z : Letter) :
    ht x s u * (ht x t v * (ht x j w * (ht x a l * (ht x b r * ht x c z)))) =
    hit x (Cedar.word (naming s t j a b u v w l r z)) := by
  let g := naming s t j a b u v w l r z
  have p : ht x s u * (ht x t v * (ht x j w * (ht x a l * (ht x b r * ht x c z)))) ≤ 1 := by
    have m (i : I) (v : Letter) : ht x i v ≤ 1 := by have := hit_cases x i v; omega
    have f (i : I) (v : Letter) (n : Nat) (q : n≤1) : ht x i v*n≤1 :=
      show _ ≤ 1*1 from Nat.mul_le_mul (m i v) q
    exact f _ _ _ (f _ _ _ (f _ _ _ (f _ _ _ (f _ _ _ (m _ _)))))
  have q := binary_hit x (Cedar.word g)
  suffices d : ht x s u * (ht x t v * (ht x j w * (ht x a l * (ht x b r * ht x c z))))=1 ↔
      hit x (Cedar.word g)=1 by
    change _ = hit x (Cedar.word g)
    omega
  rw [all_columns]
  simp only [unit_product]
  obtain ⟨st,sj,sa,sb,sc,tj,ta,tb,tc,ja,jb,jc,ab,ac,bc,all⟩ := e
  have gs : g s=u := by simp [g,naming]
  have gt : g t=v := by simp [g,naming,st.symm]
  have gj : g j=w := by simp [g,naming,sj.symm,tj.symm]
  have ga : g a=l := by simp [g,naming,sa.symm,ta.symm,ja.symm]
  have gb : g b=r := by simp [g,naming,sb.symm,tb.symm,jb.symm,ab.symm]
  have gc : g c=z := by simp [g,naming,sc.symm,tc.symm,jc.symm,ac.symm,bc.symm]
  unfold ht
  constructor
  · rintro ⟨p,q,h,i,k,f⟩ y
    rcases all y with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [gs,gt,gj,ga,gb,gc] <;> assumption
  intro y
  exact ⟨by rw [← gs]; exact y s,by rw [← gt]; exact y t,
    by rw [← gj]; exact y j,by rw [← ga]; exact y a,
    by rw [← gb]; exact y b,by rw [← gc]; exact y c⟩

end Ternary.Blackbird
