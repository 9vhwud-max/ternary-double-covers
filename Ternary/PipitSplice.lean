import Ternary.PipitPrice

/-! Mixed completions compose under insertion at two all-pair occurrences. -/
namespace Ternary.Pipit
open Lower Chart FiberPair Junco Tilia Oriole
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

open Wall Elm CometCore DawnMix Cycle Lift
variable {d j k : Nat} {a : Box j} {b : Box k}
  {A M : List (Box j)} {B N : List (Box k)}

theorem complement (p : AllPair a) :
    ∃ M : List (Box j), M.length + 1 = 2^j ∧ ∀ x, tally M x + hit a x = 1 := by
  obtain ⟨M,l,u⟩ := shell (axes_nodup j) (omitted a)
  refine ⟨M.map (restrictBox j),by rw [List.length_map,l,axes_len],?_⟩
  intro t
  obtain ⟨x,rfl⟩ := Tilia.realize t
  rw [native_mask,eval_box p];exact u x

theorem splice_mixed (l : Mixed (a::A) M) (r : Mixed (b::B) N)
    (p : AllPair a) (w : AllPair b) :
    ∃ C, Mixed (Dawn.insert A a b B) C ∧
      C.length = (2^j-1)*(2^k-1) + M.length + N.length := by
  obtain ⟨P,h,f⟩ := complement p
  obtain ⟨Q,g,u⟩ := complement w
  refine ⟨tensor P Q ++ tensor M [b] ++ tensor [a] N,?_,?_⟩
  · intro t
    let s := (splitPoint k j t).1
    let y := (splitPoint k j t).2
    have z : hit a s + tally A s + 2*tally M s = 2 := l s
    have v : hit b y + tally B y + 2*tally N y = 2 := r y
    have i := f s; have t' := u y
    simp only [Dawn.insert,count_join,count_tensor]
    have one : tally [a] s = hit a s := by simp [tally]
    have two : tally [b] y = hit b y := by simp [tally]
    change tally A s * tally [b] y + tally [a] s * tally B y +
      2*(tally P s*tally Q y + tally M s*tally [b] y + tally [a] s*tally N y) = 2
    rw [one,two]
    rcases hitBit a s with ha|ha <;> rcases hitBit b y with hb|hb <;> grind
  · simp [len_tensor,Nat.add_assoc,show 2^j-1=P.length by omega,show 2^k-1=Q.length by omega]

theorem splice_cost (l : Pure (a::A)) (p : Twice (a::A)) :
    CometCore.bill (Dawn.insert A a b B) + 2^(k+j) =
      CometCore.bill (a::A)*2^k + CometCore.bill (b::B)*2^j := by
  have u := puncture p
  rw [Dawn.insertBill u (apartRoot u (l a List.mem_cons_self)),←bill_puncture p l,Nat.pow_add]
  grind

end Ternary.Pipit
