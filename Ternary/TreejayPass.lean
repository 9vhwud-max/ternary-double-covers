import Ternary.TreejayFold

/-! Carry an external letter over one coordinate. -/
namespace Ternary.Treejay
open Cycle Lift
set_option maxHeartbeats 6930000
set_option maxRecDepth 6936

open Rustywing Amberwing Dawnfinch Emberjay
variable {d k : Nat}

def Centered (Q : Hue → Hue → Int) := ∀ i, total (fun a => Q a i)=0

def pass (z : Hue → Int) (Q : Hue → Hue → Int) (V : Point d → Int)
    (w : Hue → Point d → Int) (a : Hue) (x : Point (d+1)) : Int :=
  z x.1*w a x.2+Q a x.1*V x.2

theorem pass_rows (z : Hue → Int) {Q : Hue → Hue → Int} (h : Centered Q)
    (V : Point d → Int) {w : Hue → Point d → Int} (p : Balanced w) :
    Balanced (pass z Q V w) := by
  rintro ⟨i,x⟩
  have j := p x
  have k := h i
  simp only [pass,total] at *
  grind

theorem pass_value (z : Hue → Int) (Q : Hue → Hue → Int) (V : Point d → Int)
    (w : Hue → Point d → Int) (a : Hue) (s : Side) (b : Box d) :
    act (pass z Q V w a) (s,b) =
      dot z s*act (w a) b + dot (Q a) s*act V b := by
  rw [Emberjay.split]
  simp only [pass,linear,dot]
  grind

end Ternary.Treejay
