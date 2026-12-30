import Ternary.NightbirdBalance

/-! Binary partitions for the three labels. -/
namespace Ternary.Gliderwing
open Cycle Lift
set_option maxHeartbeats 6590000
set_option maxRecDepth 6596

open Rustywing Amberwing Greenbrow
variable {d : Nat}

def cuts (a : Hue) : (n : Nat) → List (Box n)
  | 0 => [()]
  | n+1 => front (.one a) (cuts a n) ++ front (.omitOne a) (cuts a n)

theorem size (a : Hue) (n : Nat) : (cuts a n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cuts,List.length_append,len_front,len_front,ih,Nat.pow_succ]
    omega

theorem unit (a : Hue) (n : Nat) (x : Point n) : tally (cuts a n) x = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cuts,count_join,count_front,count_front,ih]
    simp only [Side.hit]
    split <;> decide

theorem cons_label {a : Hue} {t : Side} {A : List (Box d)}
    (h : tag t = a) (u : ∀ b∈A, ∀ s∈unpack b, tag s = a)
    (b : Box (d+1)) (k : b∈front t A) : ∀ s∈unpack b, tag s = a := by
  obtain ⟨v,m,rfl⟩ := List.mem_map.mp k
  intro s w
  change s ∈ t :: unpack v at w
  rw [List.mem_cons] at w
  rcases w with rfl|w
  · exact h
  · exact u v m _ w

theorem label (a : Hue) (d : Nat) : ∀ b∈cuts a d, ∀ s∈unpack b, tag s = a := by
  induction d with
  | zero => simp [unpack]
  | succ d ih =>
    intro b h
    rw [cuts,List.mem_append] at h
    rcases h with k|k
    · exact cons_label rfl ih b k
    · exact cons_label rfl ih b k

end Ternary.Gliderwing
