import Ternary.TiliaDeficit

/-! Exact dimension maxima for number of boxes and number of odd windows. -/
namespace Ternary.Tilia
open Lower Chart FiberPair Junco
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

open CometCore Elm Cycle

variable {d m t : Nat} {G : List (Box d)}

def peak (d : Nat) :=
  if d%4 = 0 then (2*d+1)*2^d else
  if d%4 = 1 then 2*d*2^d else 2*d*2^d-2*d

def ceiling (d : Nat) :=
  if d=0 then 2 else if d=1 ∨ d=4 then 2*d+1 else 2*d

theorem profile (p : Pure G) (h : Twice G) (ne : 0 < G.length) :
    ∃ t, Atlas d G.length t ∧ 2*CometCore.bill G = G.length*2^d+2*t := by
  have e := count p h
  rw [Nat.mul_comm (2^d)] at e
  exact ⟨_,exact_spectrum.mpr ⟨ne,G,p,h,rfl,e⟩,e⟩

theorem maxima (p : Pure G) (h : Twice G) :
    G.length ≤ ceiling d ∧ CometCore.bill G ≤ peak d := by
  by_cases ne : 0 < G.length
  · obtain ⟨t,r,u⟩ := profile p h ne
    obtain ⟨x,e,q⟩ := r.deficit
    have := r.size_upper
    simp only [Gap] at q
    constructor
    · unfold ceiling;(repeat' split) <;> omega
    · clear p h ne r this
      rw [Nat.mul_assoc,Nat.add_mul,Nat.one_mul] at e
      unfold peak;simp only [Nat.add_mul,Nat.one_mul];(repeat' split) <;> omega
  have l : G = [] := List.length_eq_zero_iff.mp (by omega)
  subst G
  have z := upper_nil d
  simp [z]
where
  upper_nil (d : Nat) : CometCore.bill ([] : List (Box d)) = 0 := by
    have h := safe (G:=([] : List (Box d))) (fun _ h => by contradiction)
       (fun _ => .inl rfl) (.inr (by simp))
    simp at h;exact h

theorem peak_one (s : Nat) :
    ∃ L : List (Box (4*s+1)), Pure L ∧ Twice L ∧ L.length = 7*s+3 ∧
      CometCore.bill L = 2*(4*s+1)*2^(4*s+1) := by
  induction s with
  | zero =>
    obtain ⟨G,p,h,l,e⟩ := attained_triangle
    exact ⟨G,p,h,l,by omega⟩
  | succ s ih =>
    obtain ⟨G,p,h,l,e⟩ := ih
    cases G with
    | nil => simp at l
    | cons b B =>
      obtain ⟨L,P,H,k,c⟩ := Elm.growNine p h
      rw [show 4*(s+1)+1=4*s+1+4 by omega]
      exact ⟨L,P,H,by omega,by rw [c,e,Nat.pow_add 2 (4*s+1)];grind⟩

theorem peak_exact (d : Nat) :
    ∃ G : List (Box d), Pure G ∧ Twice G ∧ CometCore.bill G = peak d := by
  unfold peak
  split
  · rename_i w
    obtain ⟨G,p,h,l,b⟩ := Elm.amplify (d/4)
    rw [show d = 4*(d/4) by omega]
    exact ⟨G,p,h,by rw [b];grind⟩
  split
  · rename_i w
    obtain ⟨G,p,h,l,b⟩ := peak_one (d/4)
    rw [show d = 4*(d/4)+1 by omega]
    exact ⟨G,p,h,b⟩
  · exact ⟨wide d,pure_wide d,Dawn.twiceWide d,by have := Dawn.billWide d;omega⟩

theorem ceiling_exact (d : Nat) :
    ∃ G : List (Box d), Pure G ∧ Twice G ∧ G.length = ceiling d := by
  by_cases h : d=0 ∨ d=1 ∨ d=4
  · rcases h with rfl|rfl|rfl
    · obtain ⟨G,p,h,l,_⟩ := attained_point;exact ⟨G,p,h,l⟩
    · obtain ⟨G,p,h,l,_⟩ := attained_triangle;exact ⟨G,p,h,l⟩
    · obtain ⟨G,p,h,l,_⟩ := attained_affine;exact ⟨G,p,h,l⟩
  · exact ⟨wide d,pure_wide d,Dawn.twiceWide d,by rw [len_wide];unfold ceiling;(repeat' split) <;> omega⟩

end Ternary.Tilia
