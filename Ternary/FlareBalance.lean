import Ternary.FlareRebate
import Ternary.FlareFluxView
import Ternary.EmberLiftCost
/-! Eliminate every mask volume. The only graph needed in this
bound is that of the ordinary boxes restricted to each prefix point. -/
namespace Ternary.FlareAtom
open Lower Chart DawnMix EmberPattern CometCore EmberLedger FlarePick
set_option maxHeartbeats 2200000
variable {d : Nat} {A S M : List (Box (d+3))}

theorem oneCell {B N : List (Box d)} (h : Mixed B N) :
    3*2^d ≤ B.length + CometInd.edges B + 3*N.length := by
  have t := EmberLift.twice h
  have w := EmberLift.visible h
  have f := density t
  have y : CometCore.bill B = CometCore.weight B := by
    have a : tally B = fun t => 2*inner B t := by
      funext x;have := t x;unfold inner;omega
    apply congrArg (census 1 1)
    funext x;rw [CometCore.load,bit,←mass_tally,a,mass_mul];omega
  rw [y] at w
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [Nat.mul_add,Nat.mul_left_comm (2^d) 3,Nat.mul_left_comm (2^d) 3 N.length];omega

theorem cells {B : List (Box (d+3))} (h : Mixed B M) :
    81*2^d ≤ DawnMix.cost B + links B + 3*DawnMix.cost M := by
  have t (i j k : I) : Mixed (piece B i j k) (piece M i j k) := by
    intro x
    change tally (FlareFlux.panel B i j k) x + 2*tally (FlareFlux.panel M i j k) x = 2
    rw [FlareFlux.sliced,FlareFlux.sliced];exact h _
  have z := monotone (fun i j k => oneCell (t i j k))
  rw [cubeAdd,cubeAdd,EmberLedger.scale 3 (fun i j k => (piece M i j k).length),lengths,lengths] at z
  have e : cube (fun _ _ _ => 3*2^d) = 81*2^d := by simp only [cube,tri];omega
  rw [e] at z;exact z

theorem priceAdd (p : Pairs A) : DawnMix.cost (A++S) = 8*A.length + DawnMix.cost S := by
  rw [DawnMix.price,DawnMix.price]
  induction A with
  | nil => simp
  | cons r L ih =>
    obtain ⟨i,j,k⟩ := p r List.mem_cons_self
    have e := ih (fun a b => p a (List.mem_cons_of_mem r b))
    rw [List.cons_append,total_cons,e,List.length_cons,i,j,k];omega

/-- The edge count is on all ordinary boxes, across all prefix
points. No hypothesis on the multiplicity or widths of the exterior. -/
theorem balance (h : Mixed (A++S) M) (p : Pairs A) :
    384*2^d ≤ 32*A.length + 48*M.length + 2*links (A++S) +
      23*DawnMix.cost S + refund S := by
  have a := cells h
  rw [priceAdd p] at a
  have := settlement h p
  omega

theorem marginal (h : Mixed (A++S) M) (p : Pairs A) {g : Nat}
    (e : (A++S).length + M.length + g = 2^(d+3)) :
    16*A.length + 48*S.length + 48*g ≤ 2*links (A++S) + 23*DawnMix.cost S + refund S := by
  have := balance h p
  rw [List.length_append,Nat.pow_add] at e;omega

theorem remove (h : Mixed (A++S) M) (p : Pairs A)
    (e : 2*links (A++S) + 23*DawnMix.cost S + refund S ≤ 16*A.length + 48*S.length) :
    2^(d+3) ≤ (A++S).length + M.length := by
  have := balance h p
  rw [List.length_append,Nat.pow_add];omega

theorem common (h : Mixed A M) (p : Pairs A) (e : links A ≤ 8*A.length) :
    2^(d+3) ≤ A.length + M.length := by
  have a := balance (A:=A) (S:=[]) (M:=M) (by simpa using h) p
  rw [List.append_nil,pointPrice (A:=[]) (by simp [Points]),List.length_nil,
    show refund ([] : List (Box (d+3))) = 0 by rfl] at a
  rw [Nat.pow_add];omega

theorem pointRefund (q : Points S) : refund S = 21*widths S := by
  unfold refund tariff widths
  induction S with
  | nil => rfl
  | cons r S ih =>
    obtain ⟨i,j,k⟩ := q r List.mem_cons_self
    have z := ih (fun a b => q a (List.mem_cons_of_mem r b))
    rw [total_cons,total_cons,z,Nat.mul_add]
    simp [rate,first,second,third,i,j,k]

theorem sparsePoints (h : Mixed (A++S) M) (p : Pairs A) (q : Points S)
    (t : widths S ≤ S.length) (e : links (A++S) ≤ 8*A.length + 2*S.length) :
    2^(d+3) ≤ (A++S).length + M.length := by
  apply remove h p
  rw [pointPrice q,pointRefund q];omega

end Ternary.FlareAtom
