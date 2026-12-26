import Ternary.FulmarProduct

/-! An odd-support inequality on every product of a head and a tail window. -/
namespace Ternary.Fulmar
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore
variable {j d : Nat} {L : List (Box j)} {c : Window j}

variable {A : List (Block j d)} {M : List (Box (d+j))}

def mark (w : Window d) (b : Box d) := vol w b%2
def left (A : List (Block j d)) (w : Window d) (c : Window j) :=
  total A (fun a => mark w a.2*CometCore.load a.1 c)
def right (M : List (Box (d+j))) (w : Window d) (c : Window j) :=
  total M (fun b => mark w (separate d j b).2 * mark c (separate d j b).1)

theorem odd_mass (c : Window j) (w : Window d) :
    mass c (fun _ => mass w (fun _ => 1))%2 = 1 := by
  have h := mass_two (merge c w)
  rw [mass_merge] at h
  have hv : mass w (fun _ => 2) = 2 * mass w (fun _ => 1) := by
    simpa using mass_mul w 2 (fun _ => 1)
  simp only [hv,mass_mul] at h
  omega

theorem total_reduce {α : Type} (C : List α) (f g : α → Nat) :
    total C (fun a => f a*g a)%2 = total C (fun a => (f a%2)*(g a%2))%2 := by
  induction C with
  | nil => rfl
  | cons a C ih =>
    rw [total_cons,total_cons,Nat.add_mod,Nat.mul_mod,ih]
    exact (Nat.add_mod _ _ _).symm

theorem odd_cover (v : Valid A) (h : DawnMix.Mixed (stack A) M)
    (w : Window d) (c : Window j) :
    1 ≤ left A w c + right M w c := by
  have he := odd_mass c w
  have hx (x : Point j) : mass w (fun _ => 1) =
      mass w (fun y => total A (fun a => inner a.1 x * hit a.2 y)) +
      mass w (fun y => total M (fun b =>
        hit (separate d j b).1 x * hit (separate d j b).2 y)) := by
    rw [←mass_add]
    simp only [cover_eq v h]
  have hn : (mass c (fun x =>
      mass w (fun y => total A (fun a => inner a.1 x * hit a.2 y)) +
      mass w (fun y => total M (fun b =>
        hit (separate d j b).1 x * hit (separate d j b).2 y))))%2=1 := by
    simp only [←hx]; exact he
  rw [mass_add,mass_product A c w (fun a => inner a.1) Prod.snd,
    mass_product M c w (fun b => hit (separate d j b).1)
      (fun b => (separate d j b).2),Nat.add_mod] at hn
  simp only [mass_hit] at hn
  rw [total_reduce A (fun a => vol w a.2) (fun a => mass c (inner a.1)),
    total_reduce M (fun b => vol w (separate d j b).2)
      (fun b => vol c (separate d j b).1),←Nat.add_mod] at hn
  change (left A w c + right M w c)%2=1 at hn
  omega

end Ternary.Fulmar
