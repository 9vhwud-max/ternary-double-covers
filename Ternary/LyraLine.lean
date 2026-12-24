import Ternary.LyraLayer
import Ternary.Wheel

/-! A line with three full-rank edges can be completed without any further boxes meeting the line. -/
namespace Ternary.Lyra
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

variable {n : Nat}

def fixed : (d : Nat) → Point d
  | 0 => ()
  | d+1 => (2,fixed d)

def focus : (d : Nat) → Window d
  | 0 => ()
  | d+1 => (some 2,focus d)

def row (n : Nat) : Window (n+1) := (none,focus n)

private theorem fixed_eq (f : Point n → Nat) : mass (focus n) f = f (fixed n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih (fun t => f (2,t))

private theorem narrow (a : Box n) (p : Point n) : hit a p ≤ 1 := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have bit (s : Side) (x : Fin 3) : s.hit x ≤ 1 := by
      cases s <;> simp [Side.hit] <;> split <;> omega
    exact Nat.le_trans (Nat.mul_le_mul (bit a.1 p.1) (ih a.2 p.2)) (by decide)

def head (v : Fin 3) (a : Box n) : Box (n+1) := (.omitOne v,a)
def triple (a b c : Box n) := [head 0 a,head 1 b,head 2 c]

private theorem triple_vol (v : Fin 3) (a : Box n) (ha : hit a (fixed n)=1) :
    vol (row n) (head v a) = 2 := by
  have eq : vol (focus n) a = 1 := by rw [← mass_hit,fixed_eq,ha]
  change overlap none (.omitOne v) * vol (focus n) a = 2
  rw [eq,Nat.mul_one]
  revert v; decide

private theorem deficit (a b c : Box n) (p : Point (n+1)) :
    tally (triple a b c) p ≤ 2 := by
  have := narrow a p.2
  have := narrow b p.2
  have := narrow c p.2
  change (Side.omitOne 0).hit p.1 * hit a p.2 +
    ((Side.omitOne 1).hit p.1 * hit b p.2 + ((Side.omitOne 2).hit p.1 * hit c p.2 + 0)) ≤ 2
  rcases (show p.1=0 ∨ p.1=1 ∨ p.1=2 by omega) with e|e|e <;>
    simp [Side.hit,e] <;> omega

private theorem clear_volume (Q : List (Box (n+1))) (h : total Q (vol (row n)) = 0) :
    units Q (row n) = [] ∧ edges Q (row n) 0 = [] := by
  induction Q with
  | nil => exact ⟨rfl,rfl⟩
  | cons b Q ih =>
    rw [total_cons] at h
    obtain ⟨u,v⟩ := ih (by omega)
    have b0 : vol (row n) b = 0 := by omega
    unfold units edges at *
    simp only [List.filter_cons,b0,u,v]; simp

theorem complete (a b c : Box n)
    (ha : hit a (fixed n)=1) (hb : hit b (fixed n)=1) (hc : hit c (fixed n)=1) :
    ∃ L : List (Box (n+1)), Double L ∧ units L (row n) = [] ∧
      edges L (row n) 0 = triple a b c := by
  let Q := Active.Wheel.fill (fun p => 2-tally (triple a b c) p)
  have h : Double (triple a b c ++ Q) := by
    intro p
    rw [show tally (triple a b c ++ Q) p = tally (triple a b c) p + tally Q p by simp [tally]]
    exact (congrArg _ (Active.Wheel.tally_fill _ p)).trans (Nat.add_sub_of_le (deficit a b c p))
  have a0 := triple_vol 0 a ha
  have b0 := triple_vol 1 b hb
  have c0 := triple_vol 2 c hc
  have z : total Q (vol (row n)) = 0 := by
    have e := mass_tally (row n) (triple a b c ++ Q)
    rw [show tally (triple a b c ++ Q) = fun _ => 2 from funext h] at e
    have t : mass (row n) (fun _ => 2) = 6 := by
      change mass (focus n) (fun _ => 2) + mass (focus n) (fun _ => 2) +
        mass (focus n) (fun _ => 2) = 6
      rw [fixed_eq]
    simp only [t,triple,List.cons_append,List.nil_append,total_cons,a0,b0,c0] at e
    omega
  obtain ⟨u,v⟩ := clear_volume Q z
  refine ⟨_,h,?_⟩
  unfold units edges at *
  have all (w : Fin 3) (r : Box n) : isPair (axis (head w r) 0) = 1 := rfl
  simp only [triple,List.filter_append,List.filter_cons,List.filter_nil,a0,b0,c0,all,u,v]
  exact ⟨rfl,rfl⟩

end Ternary.Lyra
