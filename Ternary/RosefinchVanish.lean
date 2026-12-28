import Ternary.RosefinchSheet

/-! Cancel any extra fixed singleton by a signed test. -/
namespace Ternary.Rosefinch
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

variable {b c : Box j} {r t : Box (j+1)}

theorem off (h : Panel L) {n : Fin j} {v : Fin 3}
    (g : zed (axis b n)=0) (k : ∀ x∈L, axis x n=.one v)
    (f : Nat → Nat) (z : f 0=0) : coeff b (sheet L f)=0 := by
  induction j generalizing f with
  | zero => exact Fin.elim0 n
  | succ j ih =>
    cases n using Fin.cases with
    | zero =>
      change zed b.1=0 at g
      rw [one_coeff b (show Single L v from k) f z,g]
      simp
    | succ n =>
      have x (D : List (Box j)) (s : D ⊆ Row L)
          (p : Nat → Nat) (hz : p 0=0) : coeff b.2 (sheet D p)=0 :=
        ih (off_row h k s).1 (n:=n) g (off_row h k s).2 p hz
      rcases fork h with u|⟨a,u⟩
      · rw [pair_coeff u]
        have l (v : Fin 3) := x _ (crop_row L (some v)) f z
        have t := x _ (fun _ m => m) (shift f) (by simpa [shift] using z)
        cases b.1 <;> simp [pick,l,t]
      rw [one_coeff b u f z,x _ (fun _ m => m) f z,Int.mul_zero]

theorem absent (h : Panel L) (m : c∈L) (g : Beyond b c)
    (f : Nat → Nat) (z : f 0=0) : coeff b (sheet L f)=0 := by
  obtain ⟨i,q,w⟩ := g
  rcases h i with e|⟨v,k⟩
  · have := e c m;omega
  exact off h q k f z

def low (n : Nat) := n%2
def high (n : Nat) := n/2%2

theorem zero_sheet (L : List (Box j)) : sheet L (shift low)=(fun _ => 0) := by
  funext w;unfold sheet shift low;omega

theorem high_shift : shift high = low := by
  funext n;unfold shift high low;omega

theorem no_panel (b : Box j) (f : Nat → Nat) (z : f 0=0) :
    coeff b (sheet [] f)=0 ∧ census 1 1 (sheet (j:=j) [] f)=0 := by
  have e : sheet (j:=j) [] f=(fun _ => 0) := funext (fun _ => z)
  rw [e,coeff_zero,census_const,Nat.zero_mul]
  exact ⟨rfl,rfl⟩

end Ternary.Rosefinch
