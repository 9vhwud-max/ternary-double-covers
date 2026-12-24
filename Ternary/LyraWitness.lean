import Ternary.LyraWords

/-! Sharpness is tested on actual exact double covers, not just on arithmetical spectra. -/
namespace Ternary.Lyra
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

def SoundAt (d g : Nat) (f : Nat → Nat) : Prop :=
  ∀ (L : List (Box d)) (u : Window d) (i : Fin d), Double L → axis u i = none →
    units L u = [] → (edges L u i).length = 3 →
    144*g ≤ sum3 (fun v => endpoint f g (sliceEdges (edges L u i) i v) i)

theorem sound (s : Scheme) (d : Nat) : SoundAt d s.g s.score := by
  intro L u i h e z h3
  apply odd_endpoint s _ _ (edge_pair L u i) (even_degrees h u z i e) (by rw [h3])
  intro j hj
  refine ⟨axis u j,?_⟩
  intro b hb
  have hp := of_decide_eq_true (List.mem_filter.mp hb).2
  exact edge_compatible i e hp.1 hp.2 j hj

private theorem invoice {n g : Nat} {f : Nat → Nat} (a b c : Box n) :
    sum3 (fun v => endpoint f g (sliceEdges (triple a b c) 0 v) 0) =
    (f (pairs (head 1 b))/distance (head 1 b) (head 2 c) +
     f (pairs (head 2 c))/distance (head 1 b) (head 2 c)) +
    (f (pairs (head 0 a))/distance (head 0 a) (head 2 c) +
     f (pairs (head 2 c))/distance (head 0 a) (head 2 c)) +
    (f (pairs (head 0 a))/distance (head 0 a) (head 1 b) +
     f (pairs (head 1 b))/distance (head 0 a) (head 1 b)) := by
  rw [sum3,show sliceEdges (triple a b c) 0 0 = [head 1 b,head 2 c] from rfl,
    show sliceEdges (triple a b c) 0 1 = [head 0 a,head 2 c] from rfl,
    show sliceEdges (triple a b c) 0 2 = [head 0 a,head 1 b] from rfl]
  simp only [endpoint,List.length_cons,List.length_nil,ite_true,total_cons,total_nil,
    Nat.add_zero,show prodAt [head 1 b,head 2 c] 0 = 1 from rfl,
    show prodAt [head 0 a,head 2 c] 0 = 1 from rfl,
    show prodAt [head 0 a,head 1 b] 0 = 1 from rfl,Nat.mul_one]
  rfl

theorem test {k g x y z : Nat} {f : Nat → Nat} (s : SoundAt k g f)
    (hx : x≤k) (hy : y≤k) (hz : z≤k) (h : x+y+z = 2*k+1) :
    72*g ≤ f k/x + f k/y + f k/z := by
  cases k with
  | zero => omega
  | succ n =>
    obtain ⟨L,a,b,c,l,u,e,pa,pb,pc,dx,dy,dz⟩ := realize n x y z hx hy hz h
    have w := s L (row n) 0 l rfl u (by rw [e]; rfl)
    rw [e,invoice,pa,pb,pc,dx,dy,dz] at w
    omega

end Ternary.Lyra
