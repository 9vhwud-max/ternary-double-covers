import Ternary.PipitProduct

/-! Partitioning the complement of one marked box, and extending along a constant axis. -/
namespace Ternary.Pipit
open Lower Chart FiberPair Junco Tilia Oriole
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {I J K E H : Ax} {L A B : Fam} {M N : Cargo} {i : Nat} {x y t : W} {b : Crate}

def pointBox (w : W) : Crate := fun i => .one (w i)

theorem head_one (i : Nat) (x t : W) :
    visits [i] [pointBox x] t + hitOn [i] x t = 1 := by
  by_cases e : t i = x i <;> simp [pointBox,visits,lit,hitOn,Side.hit,e,Ne.symm]

theorem shell (d : I.Nodup) (x : W) :
    ∃ M : Cargo, M.length+1 = 2^I.length ∧ ∀ t, visits I M t + hitOn I x t = 1 := by
  induction I with
  | nil => exact ⟨[],rfl,fun _ => rfl⟩
  | cons i J ih =>
    obtain ⟨M,l,v⟩ := ih (List.nodup_cons.mp d).2
    let Q := [pairBox x] ++ M
    have a : Q.length = 2^J.length := by simp [Q];omega
    have f (t : W) : visits J Q t = 1 := by
      unfold Q;rw [visits_append,visits_pair,Nat.add_comm,v]
    let R := prod [i] [pointBox x] Q ++ prod [i] [pairBox x] M
    have r : (i::J).Perm ([i]++J) := .refl _
    refine ⟨R,?_,?_⟩
    · simp only [R,List.length_append,prod_len,a,List.length_cons,List.length_nil,
        Nat.pow_succ];omega
    intro t
    have u := head_one i x t
    have e : hitOn (i::J) x t = hitOn [i] x t * hitOn J x t := hit_append [i] J x t
    unfold R
    rw [visits_append,visits_prod d r,visits_prod d r,f,visits_pair,e,
      Nat.mul_one,Nat.add_assoc,←Nat.mul_add,v,Nat.mul_one]
    exact u

theorem extend (d : I.Nodup) (hi : i ∈ I) {v : Z} (c : Constant L i v) {q : Nat}
    (h : Realized (I.erase i) L q) : Realized I L q := by
  let x : W := fun _ => v
  obtain ⟨M,l,f⟩ := shell (d.erase i) x
  let Q := [pairBox x] ++ M
  have a : Q.length = 2^(I.erase i).length := by simp [Q];omega
  have y (t : W) : visits (I.erase i) Q t = 1 := by
    unfold Q;rw [visits_append,visits_pair,Nat.add_comm,f]
  obtain ⟨N,u,g⟩ := h
  let R := prod [i] [pointBox x] Q ++ prod [i] [pairBox x] N
  have r : I.Perm ([i]++(I.erase i)) := bring hi
  refine ⟨R,?_,?_⟩
  · intro t
    have eq : freq I L t = hitOn [i] x t * freq (I.erase i) L t := by
      unfold freq;rw [←total_scale]
      apply total_eq;intro b hb
      rw [hit_perm r,hit_append,agree_hit (x:=b) (y:=x)
        (show Agree [i] b x by intro k hk;rw [List.mem_singleton.mp hk];exact c b hb)]
    have b := head_one i x t; have w := u t
    unfold R
    rw [eq,visits_append,visits_prod d r,visits_prod d r,y,visits_pair,Nat.mul_one]
    rcases hit_bit [i] x t with e|e <;> rw [e] <;> simp only [Nat.zero_mul,Nat.one_mul] <;> omega
  · have e : I.length = (I.erase i).length+1 := by
      rw [List.length_erase_of_mem hi];have := List.length_pos_of_mem hi;omega
    rw [e,Nat.pow_succ]
    simp only [R,List.length_append,prod_len,a,List.length_cons,List.length_nil]
    omega

end Ternary.Pipit
