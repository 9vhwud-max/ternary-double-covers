import Ternary.TiliaPatch

/-! Full-line weights of the two pieces scale by the pair volume of the opposite axes. -/
namespace Ternary.Tilia
open Lower Chart FiberPair Junco
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

open scoped Classical
variable {I J K : Ax} {L M A B : Fam} {i j k l : Nat} {a b c : Z} {x y p q : W}

theorem freq_put (hn : i ∉ I) (L : Fam) (x : W) (v : Z) :
    freq I L (put x i v) = freq I L x := by
  simp only [freq,hit_put hn]

theorem single_same (P : L.Perm M) (I : Ax) : single I L = single I M := by
  have eq : freq I L = freq I M := funext fun t => total_perm P _
  rw [single,single,eq]

theorem single_nil (I : Ax) : single I [] = 0 := by
  have e := wt_scale I 0 (fun _ => 1)
  simpa [single,freq] using e

theorem fixed_single (g : Fixed L K x) (d : (K ++ J).Nodup) :
    single (K ++ J) L = 2^K.length * single J L := by
  induction K with
  | nil => simp
  | cons i K ih =>
    rw [List.cons_append] at d ⊢
    obtain ⟨a,b⟩ := List.nodup_cons.mp d
    have sub : Fixed L K x := fun y hy k hk => g y hy k (List.mem_cons_of_mem _ hk)
    have u (v : Z) :
        weight (K++J) (fun w =>
          if freq (i :: (K++J)) L (put w i v) = 1 then 1 else 0) =
        if x i = v then 0 else single (K++J) L := by
      simp only [slice_freq a]
      change single (K++J) (cut L i v) = _
      by_cases e : x i = v
      · have z : cut L i v = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro w hw
          obtain ⟨wl,wn⟩ := mem_cut.mp hw
          exact wn ((g w wl _ List.mem_cons_self).trans e)
        rw [ite_eq_left e,z,single_nil]
      · have z : cut L i v = L := by
          apply List.filter_eq_self.mpr
          intro w hw;simp [g w hw _ List.mem_cons_self,e]
        rw [ite_eq_right e,z]
    have z : single (i :: (K++J)) L = 2 * single (K++J) L := by
      rw [single,wt_cons _ _ a]
      simp only [sum3,u]
      have tri (v : Z) : v=0 ∨ v=1 ∨ v=2 := by revert v;decide
      rcases tri (x i) with e|e|e <;> simp [e] <;> omega
    rw [z,ih sub b,List.length_cons,Nat.pow_succ',Nat.mul_assoc]

theorem fixed_part (g : Fixed L I x) (i : Nat) (a : Z) :
    Fixed (part L i a) I x :=
  fun _ hy => g _ (mem_part.mp hy).1

theorem Split.line (e : Split I L J K A B x y) (d : I.Nodup) (h : Valid I L)
    (hi : i ∈ J) : FiberPair.line I L i = 2^K.length * FiberPair.line J (y :: A) i := by
  obtain ⟨a,ne,_⟩ := third (y i) (y i)
  have u := (e.nodup d).1
  have v : i ∈ I := e.axes.mem_iff.mpr (List.mem_append.mpr (.inl hi))
  have ep : I.Perm (i :: (K ++ J.erase i)) := by
    exact (e.axes.trans ((bring hi).append_right K)).trans
      (List.Perm.cons i List.perm_append_comm)
  have rem : (I.erase i).Perm (K ++ J.erase i) :=
    List.Perm.cons_inv ((bring v).symm.trans ep)
  have dn := (List.nodup_cons.mp (ep.nodup_iff.mp d)).2
  have z : part B i a = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro w hw
    obtain ⟨wl,we⟩ := mem_part.mp hw
    exact ne (we.symm.trans (e.right w wl i hi))
  have perm : (part L i a).Perm (part A i a) := by
    have t : (part L i a).Perm (part (A ++ B) i a) := e.words.filter _
    have b : part (A++B) i a = part A i a ++ part B i a := List.filter_append A B
    rw [b,z,List.append_nil] at t;exact t
  have c : part (y::A) i a = part A i a := by simp [part,ne.symm]
  rw [←line_value h d v a,←line_value (e.valid d h) u hi a,c,
    single_same perm,single_perm rem,fixed_single (fixed_part e.left i a) dn]

end Ternary.Tilia
