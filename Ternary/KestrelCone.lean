import Ternary.KestrelLayer

/-! Count a single occurrence in every shell by its three two-term polynomials. -/
namespace Ternary.Kestrel
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Violet Willow
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {L : List (Box 6)} {s t j a b c : I} {u v w : Letter} {o : I → Letter} {q : Bool}

def along (p q : Nat) (f : Nat → Nat) := p*f 0+q*f 1
def tri (m n p q r t k : Nat) :=
  along m n (fun x => along p q (fun y => along r t (fun z => mark (x+y+z) k)))
def awaySum (o : I → Letter) (s : I) (f : Letter → Nat) :=
  sum3 (fun u => if u ≠ o s then f u else 0)

theorem along_sum (o : I → Letter) (s : I) (f : Letter → Nat) (g : Nat → Nat) :
    sum3 (fun u => f u * g (selected o s u)) = along (f (o s)) (awaySum o s f) g := by
  obtain ⟨v,w,p,q,d⟩ := Sora.other (o s)
  unfold along awaySum
  rw [Sora.perm3 _ p q d,Sora.perm3 _ p q d]
  simp [selected,p,q,Nat.add_mul,Nat.add_assoc]

theorem tri_layer (o : I → Letter) (s t j : I) (f g h : Letter → Nat) (k : Nat) :
    layer o s t j k (fun u v w => f u * (g v * h w)) =
      tri (f (o s)) (awaySum o s f) (g (o t)) (awaySum o t g)
        (h (o j)) (awaySum o j h) k := by
  have turn (u v w) :
      mark (deg o s t j u v w) k * (f u * (g v * h w)) =
        f u * (g v * (h w * mark (deg o s t j u v w) k)) := by
    rw [Nat.mul_comm (mark _ _),Nat.mul_assoc,Nat.mul_assoc]
  unfold layer cube surface
  simp only [turn,sum_mul]
  simp only [deg]
  let A := fun x y z : Nat => mark (x+y+z) k
  let B := fun x y => along (h (o j)) (awaySum o j h) (A x y)
  let C := fun x => along (g (o t)) (awaySum o t g) (B x)
  have eq (u v) := along_sum o j h (A (selected o s u) (selected o t v))
  have eq2 (u) := along_sum o t g (B (selected o s u))
  unfold A at eq; unfold B A at eq2
  simp only [eq,eq2]
  exact along_sum o s f C

theorem layer_const (o : I → Letter) (s t j : I) (k m : Nat) :
    layer o s t j k (fun _ _ _ => m) = m * tri 1 2 1 2 1 2 k := by
  have x (i : I) : awaySum o i (fun _ => 1) = 2 := by
    obtain ⟨v,w,p,q,d⟩ := Sora.other (o i)
    unfold awaySum; rw [Sora.perm3 _ p q d]
    simp [p,q]
  have e := tri_layer o s t j (fun _ => 1) (fun _ => 1) (fun _ => 1) k
  simp only [x,Nat.one_mul] at e
  rw [← e,← layer_mul]
  simp only [Nat.mul_one]

def cells (L : List (Box 6)) (s t j : I) (f : Weight) : Net :=
  fun u v w => cell L s t j u v w f
def hits (o : I → Letter) (s t j : I) (k : Nat) (x : Box 6) :=
  tri (spare o s x) (chosen o s x) (spare o t x) (chosen o t x)
    (spare o j x) (chosen o j x) k
theorem layer_cells (L : List (Box 6)) (o : I → Letter) (s t j : I) (k : Nat) (f : Weight) :
    layer o s t j k (cells L s t j f) =
      total L (fun x => hits o s t j k x * f x) := by
  unfold cells cell layer
  simp only [← total_scale,cube_tot]
  apply congrArg (total L); funext x
  have q := tri_layer o s t j (ht x s) (ht x t) (ht x j) k
  change layer o s t j k _ = hits o s t j k x at q
  rw [← q]
  unfold layer
  simp only [cube,surface,← Nat.mul_assoc,sum_right]

end Ternary.Kestrel
