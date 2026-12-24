import Ternary.PipitReserve

/-! Sum the reserves over parallel sections. -/
namespace Ternary.Pipit
open Lower Chart FiberPair Junco Tilia Oriole
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {I J K E H : Ax} {L A B : Fam} {M N : Cargo} {i : Nat} {x y t : W} {b : Crate}

theorem pay (h : Fits I L M) (d : I.Nodup)
    (s : E.Sublist I) (n : 2 ≤ E.length) (e : E.length%2=0) :
    delta I M E + 3^(I.length-E.length) = prize I M E := by
  unfold delta evens allowance
  rw [ite_eq_left e,ite_eq_left e,Nat.sub_add_cancel (funding h d s n)]

theorem delta_perm (p : I.Perm J) (M : Cargo) (E : Ax) : delta I M E = delta J M E := by
  simp only [delta,evens,prize_perm p,allowance,p.length_eq]

theorem faces (h : Fits I L M) (d : I.Nodup)
    (r : I.Perm (J++K)) (s : E.Sublist J) :
    FiberPair.weight K (fun t => delta J (select K t M) E) = delta I M E := by
  have nd := List.nodup_append.mp (r.nodup_iff.mp d)
  have f := h.restrict d r
  by_cases q : E = []
  · subst E
    simp [delta_nil h d,fun t => delta_nil (f t) nd.1,FiberPair.weight,Oriole.constant]
  by_cases u : E.length%2=0
  · have v := List.length_pos_iff.mpr q
    have n : 2 ≤ E.length := by omega
    have a := pay (h.permute r) (r.nodup_iff.mp d) (s.trans (List.sublist_append_left _ _)) n u
    rw [←prize_perm r,←delta_perm r] at a
    have b : (fun t => prize J (select K t M) E) =
      fun t => delta J (select K t M) E + 3^(J.length-E.length) :=
      funext fun t => (pay (f t) nd.1 s n u).symm
    have g := distribute nd.2.1 r M E
    rw [b,wt_add] at g
    have x : FiberPair.weight K (fun _ => 3^(J.length-E.length)) =
        3^((J++K).length-E.length) := by
      unfold FiberPair.weight
      have y := s.length_le
      rw [Oriole.constant,List.length_append,←Nat.pow_add,
        show J.length-E.length+K.length=J.length+K.length-E.length by omega]
    rw [x] at g
    omega
  · simp [delta,evens,u,FiberPair.weight,Oriole.constant]

theorem bank_section (h : Fits I L M) (d : I.Nodup) (r : I.Perm (J++K)) :
    FiberPair.weight K (fun t => bank J (select K t M)) =
    total (parts J) (delta I M) := by
  unfold bank
  rw [weight_sum K (parts J) (fun t E => delta J (select K t M) E)]
  exact total_eq fun E he => faces h d r (part_sub he)

end Ternary.Pipit
