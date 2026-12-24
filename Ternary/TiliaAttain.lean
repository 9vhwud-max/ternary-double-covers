import Ternary.TiliaFirst

/-! Closing the spectrum under actual splicing. -/
namespace Ternary.Tilia
open Lower Chart FiberPair Junco
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

open Elm Wall Cycle CometCore Dawn SupportCode
variable {d : Nat} {G : List (Box d)} {a : Box d}

theorem puncture (h : Twice (a::G)) : Rooted G [a] := by
  refine ⟨by simp,?_,?_⟩ <;> intro t <;> have b := hitBit a t <;>
    have u := h t <;>
    change hit a t + tally G t = 0 ∨ hit a t + tally G t = 2 at u
  · omega
  · rw [show tally [a] t = hit a t by simp [tally]];omega

theorem bill_puncture (h : Twice (a::G)) (p : Pure (a::G)) :
    CometCore.bill G + 2^d = CometCore.bill (a::G) := by
  have r := Elm.apartRoot (puncture h) (p a List.mem_cons_self)
  have q : inner (a::G) = fun t => inner G t + hit a t := by
    funext t;have u := h t;have := hitBit a t
    change hit a t + tally G t = 0 ∨ hit a t + tally G t = 2 at u
    unfold inner;change (hit a t+tally G t)/2 = _;omega
  have y : load (a::G) = fun x => load G x + oddHit x a := by
    funext x;have := r x
    unfold load oddHit at *
    rw [q,mass_add,mass_hit];omega
  rw [CometCore.bill,CometCore.bill,y,census_add,odd_count]

def Attained (d m t : Nat) :=
  ∃ H : List (Box d), Pure H ∧ Twice H ∧ H.length = m ∧ 2*CometCore.bill H = m*2^d + 2*t

theorem Attained.join {j k m n t u : Nat} (a : Attained j m t) (b : Attained k n u)
    (e : 2 ≤ m) (f : 2 ≤ n) :
    Attained (j+k) (m+n-2) (2^k*t+2^j*u) := by
  obtain ⟨A,p,h,w,l⟩ := a
  obtain ⟨B,q,g,v,r⟩ := b
  cases A with
  | nil => simp at w;omega
  | cons x A =>
    cases B with
    | nil => simp at v;omega
    | cons y B =>
      have z := puncture g
      refine ⟨_,pureInsert q p,twiceInsert z h,?_,?_⟩
      · rw [insertLen];rw [List.length_cons] at w v;omega
      · have sum := bill_puncture g q
        rw [insertBill z (apartRoot z (q y List.mem_cons_self)),Nat.pow_add]
        have a := congrArg (fun c => c * 2^k) l
        have b := congrArg (fun c => c * 2^j) r
        have c := congrArg (fun c => c * 2^j * 2^k)
          (show m+n-2+2=m+n by omega)
        have s := congrArg (fun c => c * 2^j) sum
        grind

end Ternary.Tilia
