import Ternary.KestrelSpots

/-! Only four shell profiles survive the integral incidence equations. -/
namespace Ternary.Kestrel
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Violet Willow
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {L : List (Box 6)} {s t j a b c : I} {u v w : Letter} {o : I → Letter} {q : Bool}

theorem layer_joint (h : Block L o true s t j) {k : Nat} (e : 0 < k) :
    col0 k * bins L o s t j 0 + col1 k * bins L o s t j 1 +
    col2 k * bins L o s t j 2 + col3 k * bins L o s t j 3 + 6 * spots L o s t j k =
    6 * tri 1 2 1 2 1 2 k := by
  let f := cells L s t j (core s t j)
  let g := weak L s t j
  have y : layer o s t j k (fun u v w => f u v w + 6*g u v w) =
      layer o s t j k (fun _ _ _ => 6) := by
    apply layer_eq; intro u v w r
    obtain ⟨a,_,_,_,d⟩ := J_cell h (u:=u) (v:=v) (w:=w) (r.symm ▸ e)
    exact (congrArg (fun z => z + 6*g u v w) a).trans d
  have p := layer_add o s t j k f (fun u v w => 6*g u v w)
  have tk := layer_mul o s t j k g 6
  have u := layer_core L o s t j k
  have q := layer_const o s t j k 6
  exact (congr (congrArg Nat.add u) tk).symm.trans (p.symm.trans (y.trans q))

def Cases (a b c z e : Nat) : Prop :=
    (a=0 ∧ b=0 ∧ c=2 ∧ z=18 ∧ e=0) ∨
    (a=0 ∧ b=3 ∧ c=0 ∧ z=18 ∧ e=6) ∨
    (a=1 ∧ b=1 ∧ c=1 ∧ z=18 ∧ e=6) ∨
    (a=2 ∧ b=2 ∧ c=0 ∧ z=17 ∧ e=4)

theorem four_cases (a b c d e f g : Nat) (x : a+2*b+3*c=6)
    (p : 3*d+2*e+6*a=36) (q : 3*d+4*e+4*f+6*b=72)
    (r : d+2*e+4*f+8*g+6*c=48) :
    Cases a b c (d+e+f+g) d := by
  have ru : d+8*g+6*a+6*c=12+6*b := by omega
  have rv : 6*b ≤ 12*a+3*d := by omega
  have rw : 3*d+6*a ≤ 36 := by omega
  have rz : 8*(d+e+f+g)+6*(a+b+c)=156+d := by omega
  generalize d+e+f+g = z at rz ⊢
  clear p q r
  have y : c=0 ∨ c=1 ∨ c=2 := by omega
  rcases y with rfl|rfl|rfl
  · have b0 : b=0 ∨ b=1 ∨ b=2 ∨ b=3 := by omega
    rcases b0 with rfl|rfl|rfl|rfl
    · omega
    · omega
    · have e0 : g=1 := by omega
      exact .inr (.inr (.inr ⟨by omega,rfl,rfl,by omega,by omega⟩))
    have e0 : g=3 := by omega
    exact .inr (.inl ⟨by omega,rfl,rfl,by omega,by omega⟩)
  · have b0 : b=1 := by omega
    have e0 : g=0 := by omega
    exact .inr (.inr (.inl ⟨by omega,b0,rfl,by omega,by omega⟩))
  exact .inl ⟨by omega,by omega,rfl,by omega,by omega⟩


def atZero (L : List (Box 6)) (o : I → Letter) (s t j : I) (f : Weight) :=
  cell L s t j (o s) (o t) (o j) f

theorem J_cases (h : Block L o true s t j) :
    Cases (spots L o s t j 1) (spots L o s t j 2) (spots L o s t j 3)
      (total L (core s t j)) (atZero L o s t j (core s t j)) := by
  change Cases _ _ _ _ (mid o s t j (cells L s t j (core s t j)))
  rw [mid_core,core_sum L o s t j]
  have p := layer_joint h (show 0<1 by decide)
  have q := layer_joint h (show 0<2 by decide)
  have r := layer_joint h (show 0<3 by decide)
  change 3*_+2*_+0*_+0*_+6*_=36 at p
  change 3*_+4*_+4*_+0*_+6*_=72 at q
  change 1*_+2*_+4*_+8*_+6*_=48 at r
  simp only [Nat.zero_mul,Nat.add_zero,Nat.one_mul] at p q r
  exact four_cases _ _ _ _ _ _ _ (weighted_spots h) p q r

end Ternary.Kestrel
