import Ternary.KestrelJJoint

/-! Shells of the 27-point array, indexed by the number of selected coordinates. -/
namespace Ternary.Kestrel
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Violet Willow
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {L : List (Box 6)} {s t j a b c : I} {u v w : Letter} {o : I → Letter} {q : Bool}

def deg (o : I → Letter) (s t j : I) (u v w : Letter) :=
  selected o s u + selected o t v + selected o j w

def layer (o : I → Letter) (s t j : I) (k : Nat) (f : Net) :=
  cube (fun u v w => mark (deg o s t j u v w) k * f u v w)

def mid (o : I → Letter) (s t j : I) (f : Net) := f (o s) (o t) (o j)

theorem deg_rot (o : I → Letter) (s t j : I) (u v w : Letter) :
    deg o s t j u v w = deg o t j s v w u := by unfold deg; omega

theorem deg_pos (o : I → Letter) (s t j : I) (u v w : Letter) :
    0 < deg o s t j u v w ↔ u≠o s ∨ v≠o t ∨ w≠o j := by
  by_cases a : u=o s <;> by_cases b : v=o t <;> by_cases c : w=o j <;>
    simp [deg,selected,a,b,c]

theorem deg_range (o : I → Letter) (s t j : I) (u v w : Letter) :
    deg o s t j u v w ≤ 3 := by
  unfold deg selected; split <;> split <;> split <;> decide

theorem cube_eq {f g : Net} (e : ∀ u v w, f u v w = g u v w) : cube f=cube g :=
  congrArg cube (funext fun u => funext fun v => funext (e u v))

theorem layer_eq {k : Nat} {f g : Net} (e : ∀ u v w, deg o s t j u v w=k → f u v w = g u v w) :
    layer o s t j k f = layer o s t j k g := by
  apply cube_eq; intro u v w
  by_cases n : deg o s t j u v w=k
  · rw [e u v w n]
  simp [mark,n]

theorem layer_add (o : I → Letter) (s t j : I) (k : Nat) (f g : Net) :
    layer o s t j k (fun u v w => f u v w + g u v w) =
      layer o s t j k f + layer o s t j k g := by
  simp only [layer,Nat.mul_add,cube_add]

theorem layer_mul (o : I → Letter) (s t j : I) (k : Nat) (f : Net) (r : Nat) :
    layer o s t j k (fun u v w => r * f u v w) = r * layer o s t j k f := by
  unfold layer; rw [← cube_mul]
  apply cube_eq; intro u v w
  exact Nat.mul_left_comm _ _ _

theorem sum_delta (i : Letter) (f : Letter → Nat) :
    sum3 (fun u => mark u.val i.val * f u) = f i := by
  rcases three_letters i with rfl|rfl|rfl <;> simp [sum3,mark]

theorem layer_mid (o : I → Letter) (s t j : I) (f : Net) :
    layer o s t j 0 f = mid o s t j f := by
  have e (u v w : Letter) : mark (deg o s t j u v w) 0 =
      mark u.val (o s).val * (mark v.val (o t).val * mark w.val (o j).val) := by
    simp only [mark,deg,selected,Fin.val_inj]
    by_cases a : u=o s <;> by_cases b : v=o t <;> by_cases c : w=o j <;>
      simp [a,b,c]
  simp only [layer,cube,surface,e,Nat.mul_assoc,sum_mul,sum_delta,mid]

theorem split_mark (r : Nat) (h : r≤3) :
    mark r 0 + mark r 1 + mark r 2 + mark r 3 = 1 ∧
    mark r 1 + 2*mark r 2 + 3*mark r 3 = r := by
  rcases (show r=0 ∨ r=1 ∨ r=2 ∨ r=3 by omega) with rfl|rfl|rfl|rfl <;> decide

theorem layer_sum (o : I → Letter) (s t j : I) (f : Net) :
    cube f = mid o s t j f + layer o s t j 1 f +
      layer o s t j 2 f + layer o s t j 3 f := by
  rw [← layer_mid]; unfold layer; simp only [← cube_add]
  apply cube_eq; intro u v w
  simp only [← Nat.add_mul,(split_mark _ (deg_range o s t j u v w)).1,Nat.one_mul]

theorem layer_score (o : I → Letter) (s t j : I) (f : Net) :
    cube (fun u v w => deg o s t j u v w * f u v w) =
      layer o s t j 1 f + 2*layer o s t j 2 f + 3*layer o s t j 3 f := by
  unfold layer; simp only [← cube_mul,← cube_add]
  apply cube_eq; intro u v w
  simp only [← Nat.mul_assoc,← Nat.add_mul,(split_mark _ (deg_range o s t j u v w)).2]

end Ternary.Kestrel
