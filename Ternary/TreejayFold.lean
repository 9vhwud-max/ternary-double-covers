import Ternary.EmberjayCoverage

/-! Contract the first side against a zero-sum family. -/
namespace Ternary.Treejay
open Cycle Lift
set_option maxHeartbeats 6930000
set_option maxRecDepth 6936

open Rustywing Amberwing Dawnfinch Emberjay
variable {d k : Nat}

def Balanced (w : Hue → Point d → Int) := ∀ x, total (fun a => w a x)=0

def foldIn (z : Hue → Int) (e : Int) (V : Point d → Int) (w : Hue → Point d → Int)
    (x : Point (d+1)) : Int := z x.1 * V x.2 + e * w x.1 x.2

theorem mass_rows {w : Hue → Point d → Int} (h : Balanced w) :
    total (fun i => mass (w i))=0 := by
  change mass (w 0)+mass (w 1)+mass (w 2)=0
  rw [←Emberjay.add,←Emberjay.add]
  have p : (fun x => w 0 x+w 1 x+w 2 x) = fun _ => (0:Int) := funext h
  rw [p,zero]

theorem act_rows {w : Hue → Point d → Int} (h : Balanced w) (b : Box d) :
    total (fun i => act (w i) b)=0 := by
  apply mass_rows (w:=fun i x => w i x*(hit b x : Int))
  intro x
  unfold total
  simp only [←Int.add_mul]
  rw [show w 0 x+w 1 x+w 2 x=0 from h x,Int.zero_mul]

theorem fold_mass (z : Hue → Int) (e : Int) (V : Point d → Int)
    {w : Hue → Point d → Int} (h : Balanced w) :
    mass (foldIn z e V w) = total z*mass V := by
  have a := mass_rows h
  rw [mass]
  simp only [foldIn,total,Emberjay.add,scalar]
  unfold total at a
  grind

theorem fold_value (z : Hue → Int) (e : Int) (V : Point d → Int)
    {w : Hue → Point d → Int} (h : Balanced w) (s : Side) (b : Box d) :
    act (foldIn z e V w) (s,b) =
      dot z s*act V b + e*sign s*act (w (tag s)) b := by
  rw [Emberjay.split]
  have h1 := select _ (act_rows h b) s
  simp only [foldIn,linear,dot] at *
  grind

end Ternary.Treejay
