import Ternary.TiliaWeight

/-! Exact accounting for a split; constant coordinates contribute no new lines. -/
namespace Ternary.Tilia
open Lower Chart FiberPair Junco
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

open scoped Classical
variable {I J K : Ax} {L M A B : Fam} {i j k l : Nat} {a b c : Z} {x y p q : W}

theorem Split.full (e : Split I L J K A B x y) (d : I.Nodup) (h : Valid I L) :
    FiberPair.full I L = 2^K.length * FiberPair.full J (y :: A) +
      2^J.length * FiberPair.full K (x :: B) := by
  have t : total J (FiberPair.line I L) = total J (fun i => 2^K.length * FiberPair.line J (y::A) i) :=
    total_eq (fun _ => e.line d h)
  have u : total K (FiberPair.line I L) = total K (fun i => 2^J.length * FiberPair.line K (x::B) i) :=
    total_eq (fun _ => e.flip.line d h)
  have v : total (J ++ K) (FiberPair.line I L) = total J (FiberPair.line I L) + total K (FiberPair.line I L) := by
    simp [total]
  rw [FiberPair.full,total_perm e.axes,v,t,u,total_scale,total_scale];rfl

def Constant (L : Fam) (i : Nat) (v : Z) := ∀ x ∈ L, x i = v

theorem dark (h : Valid I L) (d : I.Nodup) (g : ¬Live I L) :
    ∃ i ∈ I, ∃ v, Constant L i v := by
  unfold Live at g
  obtain ⟨i,w⟩ := Classical.not_forall.mp g
  have hi : i ∈ I := Classical.byContradiction fun ne => w (fun e => (ne e).elim)
  refine ⟨i,hi,?_⟩
  cases L with
  | nil => exact ⟨0,by simp [Constant]⟩
  | cons x L =>
    refine ⟨x i,fun y hy => ?_⟩
    exact Classical.byContradiction fun ne => w (fun _ => alive h d hi hy List.mem_cons_self ne)

theorem Constant.rest (r : Constant L i a) (h : Valid I L)
    (d : I.Nodup) (hi : i ∈ I) : Valid (I.erase i) L := by
  obtain ⟨t,v,_⟩ := third a a
  have keep : cut L i t = L := by
    apply List.filter_eq_self.mpr
    intro w hw;simp [r w hw,v.symm]
  exact keep ▸ h.slice d hi t

theorem Constant.lines (r : Constant L i a) (h : Valid I L)
    (d : I.Nodup) (hi : i ∈ I) :
    full I L = 2*full (I.erase i) L := by
  have lose : cut L i a = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro w hw
    obtain ⟨wl,wu⟩ := mem_cut.mp hw
    exact wu (r w wl)
  have keep (u : Z) (ne : u ≠ a) : cut L i u = L := by
    apply List.filter_eq_self.mpr
    intro w hw;simp [r w hw,ne.symm]
  have nil : full (I.erase i) [] = 0 := by
    unfold full
    have e (j) : line (I.erase i) [] j = 0 := single_nil _
    rw [funext e,total_const,Nat.zero_mul]
  obtain ⟨t,u,v,w,x⟩ := twoOthers a
  have p : part L i t = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro z hz
    obtain ⟨l,g⟩ := mem_part.mp hz
    exact v (g.symm.trans (r z l))
  rw [full_slice L d hi,←line_value h d hi t,p,single_nil,
    sum_order v.symm w.symm x,lose,nil,keep t v,keep u w]
  omega

end Ternary.Tilia
